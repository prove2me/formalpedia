-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalFrozenTerminalExcessTendstoZero
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T23:33:03.487046+00:00
-- url     : https://prove2.me/submissions/3bf5e9fa-8ec2-4533-a9ff-afcb2f9b2372

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalFrozenTerminalExcessAux (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω

/-- At positive ruin the payable cumulative mass has no jump: its value on
the left converges to the actual left-continuous strategy evaluated there,
not to the right-limit strategy which would include a forbidden atom. -/
private theorem classicalRightLimitTendstoPrepayment
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => rightLimit D s ω) (𝓝[<] t) (𝓝 (D t ω)) := by
  have hleft : Tendsto (fun s : ℝ≥0 => D s ω) (𝓝[<] t) (𝓝 (D t ω)) :=
    (hD.2.2.1 ω t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    filter_upwards [(tendsto_order.1 hleft).1 l hl] with s hs
    exact hs.trans_le (at_le_rightLimit D hD ω s)
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rightLimit_le_later D hD ω hs).trans_lt hu

/-- The only potentially unfavorable cell in a funded classical mesh is
the one straddling the localization clock. At strict survival the limiting
last payment is funded; at positive ruin its frozen increment tends to zero.
Thus the positive excess of the actual last cash-and-correction vanishes. -/
theorem solution (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q : ℝ) (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : 0 < θ) (hδ : 0 ≤ δ) (hR : x + δ + X.X θ ω ≤ R)
    (a b : ℕ → ℝ≥0) (ha : Tendsto a atTop (𝓝[<] θ))
    (hb : Tendsto b atTop (𝓝[Ici θ] θ))
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z) :
    let A := classicalFrozenTerminalExcessAux X D x ω θ
    Tendsto (fun m => max 0
      (Real.exp (-(q * (b m : ℝ))) *
        (A (b m) - A (a m) +
          (w (x + δ + X.X (b m) ω - A (b m)) -
           w (x + δ + X.X (b m) ω - A (a m)))))) atTop (𝓝 0) := by
  classical
  show Tendsto (fun m => max 0
      (Real.exp (-(q * (b m : ℝ))) *
        (classicalFrozenTerminalExcessAux X D x ω θ (b m) - classicalFrozenTerminalExcessAux X D x ω θ (a m) +
          (w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m)) -
           w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m))))))
    atTop (𝓝 0)
  have ha_lt : ∀ᶠ m in atTop, a m < θ := ha.eventually self_mem_nhdsWithin
  have hb_ge : ∀ᶠ m in atTop, θ ≤ b m := hb.eventually self_mem_nhdsWithin
  have hb_nhds : Tendsto b atTop (𝓝 θ) := hb.mono_right nhdsWithin_le_nhds
  have hAa : Tendsto (fun m => classicalFrozenTerminalExcessAux X D x ω θ (a m)) atTop
      (𝓝 (D θ ω)) := by
    refine Tendsto.congr' ?_
      ((classicalRightLimitTendstoPrepayment D hD.1 ω θ).comp ha)
    filter_upwards [ha_lt] with m hm
    simp [classicalFrozenTerminalExcessAux, hm]
  have hXb : Tendsto (fun m => X.X (b m) ω) atTop (𝓝 (X.X θ ω)) := by
    have hXcont : Tendsto (fun s => X.X s ω) (𝓝[Ici θ] θ) (𝓝 (X.X θ ω)) :=
      X.rightCont ω θ
    exact hXcont.comp hb
  have hy : Tendsto (fun m => x + δ + X.X (b m) ω) atTop
      (𝓝 (x + δ + X.X θ ω)) :=
    tendsto_const_nhds.add hXb
  have hcoe_b : Tendsto (fun m => (b m : ℝ)) atTop (𝓝 (θ : ℝ)) := by
    simpa using hb_nhds
  have hexp : Tendsto (fun m => Real.exp (-(q * (b m : ℝ)))) atTop
      (𝓝 (Real.exp (-(q * (θ : ℝ))))) := by
    have h1 : Tendsto (fun m => -(q * (b m : ℝ))) atTop
        (𝓝 (-(q * (θ : ℝ)))) :=
      (tendsto_const_nhds.mul hcoe_b).neg
    exact (Real.continuous_exp.tendsto _).comp h1
  have hDθ_nonneg : 0 ≤ D θ ω := by
    have hmono : D 0 ω ≤ D θ ω :=
      hD.1.2.1 ω (show (0 : ℝ≥0) ≤ θ by simp)
    rw [hD.1.1 ω] at hmono
    exact hmono
  by_cases hsurv : θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω
  · -- Strict survival at `θ`: the frozen payment is the right limit, which
    -- admissibility funds, and `w` gains at least the jump size.
    have hsurv_lt : (θ : ℝ≥0∞) < ruinTime X x D ω := by
      rcases hsurv with h0 | hlt
      · exact absurd h0 (ne_of_gt hθ)
      · exact hlt
    have hAb : Tendsto (fun m => classicalFrozenTerminalExcessAux X D x ω θ (b m)) atTop
        (𝓝 (rightLimit D θ ω)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hb_ge] with m hm
      simp [classicalFrozenTerminalExcessAux, not_lt.mpr hm, hsurv]
    have hu : Tendsto
        (fun m => x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m))
        atTop (𝓝 (x + δ + X.X θ ω - rightLimit D θ ω)) :=
      hy.sub hAb
    have hv : Tendsto
        (fun m => x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m))
        atTop (𝓝 (x + δ + X.X θ ω - D θ ω)) :=
      hy.sub hAa
    have hwu : Tendsto
        (fun m => w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m)))
        atTop (𝓝 (w (x + δ + X.X θ ω - rightLimit D θ ω))) :=
      (hw.continuous.tendsto _).comp hu
    have hwv : Tendsto
        (fun m => w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m)))
        atTop (𝓝 (w (x + δ + X.X θ ω - D θ ω))) :=
      (hw.continuous.tendsto _).comp hv
    have hE : Tendsto
        (fun m => classicalFrozenTerminalExcessAux X D x ω θ (b m)
            - classicalFrozenTerminalExcessAux X D x ω θ (a m)
          + (w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m))
            - w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m))))
        atTop (𝓝 ((rightLimit D θ ω - D θ ω)
          + (w (x + δ + X.X θ ω - rightLimit D θ ω)
            - w (x + δ + X.X θ ω - D θ ω)))) :=
      (hAb.sub hAa).add (hwu.sub hwv)
    have hc : Tendsto
        (fun m => Real.exp (-(q * (b m : ℝ)))
          * (classicalFrozenTerminalExcessAux X D x ω θ (b m)
              - classicalFrozenTerminalExcessAux X D x ω θ (a m)
            + (w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m))
              - w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m)))))
        atTop (𝓝 (Real.exp (-(q * (θ : ℝ)))
          * ((rightLimit D θ ω - D θ ω)
            + (w (x + δ + X.X θ ω - rightLimit D θ ω)
              - w (x + δ + X.X θ ω - D θ ω))))) :=
      hexp.mul hE
    have hadm : rightLimit D θ ω - D θ ω ≤ x + X.X θ ω - D θ ω :=
      hD.2 ω θ (Or.inr hsurv_lt)
    have hC_le : rightLimit D θ ω ≤ x + X.X θ ω := by linarith
    have hLu_nonneg : 0 ≤ x + δ + X.X θ ω - rightLimit D θ ω := by
      linarith [hC_le, hδ]
    have hLu_le_Lv : x + δ + X.X θ ω - rightLimit D θ ω
        ≤ x + δ + X.X θ ω - D θ ω := by
      have hge := at_le_rightLimit D hD.1 ω θ
      linarith
    have hLv_le_R : x + δ + X.X θ ω - D θ ω ≤ R := by
      linarith [hR, hDθ_nonneg]
    have hw_diff : Differentiable ℝ (fun z => w z - z) :=
      hw.sub differentiable_id
    have hmono : MonotoneOn (fun z => w z - z) (Icc 0 R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      · exact hw_diff.continuous.continuousOn
      · exact hw_diff.differentiableOn
      · intro y hy
        rw [interior_Icc] at hy
        have hyIcc : y ∈ Icc 0 R := ⟨hy.1.le, hy.2.le⟩
        have hderiv : deriv (fun z => w z - z) y = deriv w y - 1 := by
          have h := deriv_fun_sub (hw y) differentiableAt_id
          simpa using h
        rw [hderiv]
        have := hw' y hyIcc
        linarith
    have hLu_mem : x + δ + X.X θ ω - rightLimit D θ ω ∈ Icc 0 R :=
      ⟨hLu_nonneg, hLu_le_Lv.trans hLv_le_R⟩
    have hLv_mem : x + δ + X.X θ ω - D θ ω ∈ Icc 0 R :=
      ⟨hLu_nonneg.trans hLu_le_Lv, hLv_le_R⟩
    have hle := hmono hLu_mem hLv_mem hLu_le_Lv
    have hE_nonpos : (rightLimit D θ ω - D θ ω)
        + (w (x + δ + X.X θ ω - rightLimit D θ ω)
          - w (x + δ + X.X θ ω - D θ ω)) ≤ 0 := by
      linarith
    have hprod_nonpos : Real.exp (-(q * (θ : ℝ)))
        * ((rightLimit D θ ω - D θ ω)
          + (w (x + δ + X.X θ ω - rightLimit D θ ω)
            - w (x + δ + X.X θ ω - D θ ω))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hE_nonpos
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hc
    rw [max_eq_left hprod_nonpos] at hmax
    exact hmax
  · -- Ruin at or before `θ`: the frozen payment is `D θ ω`, the same limit
    -- as from the left, so the whole bracket tends to zero.
    have hAb : Tendsto (fun m => classicalFrozenTerminalExcessAux X D x ω θ (b m)) atTop
        (𝓝 (D θ ω)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hb_ge] with m hm
      simp [classicalFrozenTerminalExcessAux, not_lt.mpr hm, hsurv]
    have hu : Tendsto
        (fun m => x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m))
        atTop (𝓝 (x + δ + X.X θ ω - D θ ω)) :=
      hy.sub hAb
    have hv : Tendsto
        (fun m => x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m))
        atTop (𝓝 (x + δ + X.X θ ω - D θ ω)) :=
      hy.sub hAa
    have hwu : Tendsto
        (fun m => w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m)))
        atTop (𝓝 (w (x + δ + X.X θ ω - D θ ω))) :=
      (hw.continuous.tendsto _).comp hu
    have hwv : Tendsto
        (fun m => w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m)))
        atTop (𝓝 (w (x + δ + X.X θ ω - D θ ω))) :=
      (hw.continuous.tendsto _).comp hv
    have hE : Tendsto
        (fun m => classicalFrozenTerminalExcessAux X D x ω θ (b m)
            - classicalFrozenTerminalExcessAux X D x ω θ (a m)
          + (w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m))
            - w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m))))
        atTop (𝓝 0) := by
      have h := (hAb.sub hAa).add (hwu.sub hwv)
      simpa using h
    have hc : Tendsto
        (fun m => Real.exp (-(q * (b m : ℝ)))
          * (classicalFrozenTerminalExcessAux X D x ω θ (b m)
              - classicalFrozenTerminalExcessAux X D x ω θ (a m)
            + (w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (b m))
              - w (x + δ + X.X (b m) ω - classicalFrozenTerminalExcessAux X D x ω θ (a m)))))
        atTop (𝓝 0) := by
      simpa using hexp.mul hE
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hc
    simpa using hmax


