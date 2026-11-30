-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_original_finitecap_frozen_discount_gap_expected_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:39:27.176462+00:00
-- url     : https://prove2.me/submissions/b210385a-42d9-437f-aa99-b7c0280a7dec

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_15.hex_9b.Thm_AvramDividend_Classical_avram_a22_original_finitecap_candidate_compact_absolute_bound
import Theorems.hex_72.hex_92.Thm_AvramDividend_Classical_avram_gbB76_original_interior_caplinear_value_exact_minplus_positive_part
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_37.hex_c1.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_finite_cap_linear_extension_exponential_envelope_exists
import Theorems.hex_71.hex_6b.Thm_AvramDividend_Classical_dividendStrategy_path_nonneg
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_54.hex_a5.Thm_AvramDividend_Classical_avram_jump6_B_original_strict_precontact_rightLimit_le_later_dividend_20261119
import Theorems.hex_de.hex_2b.Thm_AvramDividend_Classical_avram_b250_original_ruinclipped_true_physical_stopped_cell_width_and_clock_monotone
import Theorems.hex_77.hex_08.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_nonnegative_discount_exp_lipschitz
import Theorems.hex_80.hex_59.Thm_AvramDividend_Classical_postPaymentReserve_nonnegative_strictly_before_ruin
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_23.hex_bf.Thm_AvramDividend_Classical_avram_f6_original_UBV_alltheta_finitehorizon_runningSup_exp_integrable
import Theorems.hex_af.hex_63.Thm_AvramDividend_Classical_avram_a07_finitecap_jump_clipped_driver_mesh_eventual_integrable
import Theorems.hex_94.hex_6d.Thm_AvramDividend_Classical_avram_a07_original_finitecap_frozen_allmesh_integrable
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-- Approximate Lipschitz bound with a separate zero-boundary jump charge. -/
private theorem gap_scalar (w : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ContinuousOn w (Ici 0)) (hn : ∀ z < 0, w z = 0)
    (ε : ℝ) (he : 0 < ε) :
    let V : ℝ → ℝ := fun z => if z ≤ c then w z else w c + (z-c)
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ≤ b →
      V b - V a ≤ ε + L * (b-a) + (if a < 0 ∧ 0 ≤ b then w 0 else 0) := by
  classical
  intro V
  have hcont : ContinuousOn w (Icc 0 c) := hw.mono fun _ h => h.1
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hsmall⟩ := huc ε he
  obtain ⟨K, hK, hbound⟩ := avram_a22_original_finitecap_candidate_compact_absolute_bound w c hc hcont
  let L := 2*K/δ
  have hL : 0 ≤ L := div_nonneg (by positivity) hδ.le
  have hlocal (r s : ℝ) (hr : r ∈ Icc 0 c) (hs : s ∈ Icc 0 c) (hrs : r ≤ s) :
      w s - w r ≤ ε + L * (s-r) := by
    by_cases hd : s-r < δ
    · have hh := hsmall s hs r hr (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs)] using hd)
      rw [Real.dist_eq] at hh
      have h := le_abs_self (w s - w r)
      nlinarith [mul_nonneg hL (sub_nonneg.mpr hrs)]
    · have h₁ := (abs_le.mp (hbound r hr.1 hr.2)).1
      have h₂ := (abs_le.mp (hbound s hs.1 hs.2)).2
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt hd) hL
      have heq : L * δ = 2*K := div_mul_cancel₀ _ hδ.ne'
      linarith
  let p : ℝ → ℝ := fun z => min (max z 0) c
  let r : ℝ → ℝ := fun z => max (z-c) 0
  have hp (z : ℝ) : p z ∈ Icc 0 c :=
    ⟨le_min (le_max_right _ _) hc, min_le_right _ _⟩
  have heq (z : ℝ) : V z = w (p z) + r z - (if z < 0 then w 0 else 0) := by
    by_cases hz : z < 0
    · have hzc : z ≤ c := hz.le.trans hc
      have hsub : z-c ≤ 0 := sub_nonpos.mpr hzc
      simp [V, p, r, hz, hzc, hn z hz, max_eq_right hz.le, min_eq_left hc,
        max_eq_right hsub]
    · have hz' : 0 ≤ z := le_of_not_gt hz
      rw [show V z = w (min z c) + max (z-c) 0 from
        avram_gbB76_original_interior_caplinear_value_exact_minplus_positive_part w c z]
      simp [p, r, hz, max_eq_left hz']
  refine ⟨L+1, by linarith, ?_⟩
  intro a b hab
  have hpmono : p a ≤ p b := min_le_min (max_le_max hab le_rfl) le_rfl
  have hpdist : p b - p a ≤ b-a := by
    dsimp [p]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have hrdist : r b - r a ≤ b-a := by
    dsimp [r]
    simp only [max_def]
    split_ifs <;> linarith
  have hwbound := hlocal (p a) (p b) (hp a) (hp b) hpmono
  have hmul := mul_le_mul_of_nonneg_left hpdist hL
  rw [heq a, heq b]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp [ha, hb, not_le.mpr hb]
    nlinarith
  · simp [ha, hb, le_of_not_gt hb]
    nlinarith
  · linarith
  · simp [ha, hb]
    nlinarith

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hFinite : C ≠ ⊤) :
  let V : ℝ → ℝ := fun z => if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let dPaid : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω then rightLimit D t ω else D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω - dPaid t ω
  let Δ : ℕ → ℝ≥0 := fun m => (n : ℝ≥0) / ((m : ℝ≥0) + 1)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun m i ω => min ((i : ℝ≥0) * Δ m) (τ ω)
  let cell : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s t ω =>
    (E t - E s) * V (Y t ω) +
      E s * (V (x + X.X t ω - dPaid s ω) - V (Y s ω))
  let Source : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    cell (g m i ω) (g m (i + 1) ω) ω
  let Frozen : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    (E (g m (i + 1) ω) * V (x + X.X (g m (i + 1) ω) ω -
      dPaid (g m i ω) ω) - E (g m i ω) * V (Y (g m i ω) ω))
  let Gap : ℕ → Ω → ℝ := fun m ω => Source m ω - Frozen m ω
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    (∫ ω, Gap m ω ∂P) ≤ ε := by 
  classical
  intro V E dPaid Y Δ g cell Source Frozen Gap
  have hDstrat : IsDividendStrategy 𝓕 D := hD.1.1
  have hτeq' (ω : Ω) : (τ ω : ℝ≥0∞) =
      min (ruinTime X x D ω) (n : ℝ≥0∞) := by
    rw [hτeq ω, ENNReal.coe_toNNReal]
    exact ne_top_of_le_ne_top (by simp) (min_le_right _ _)
  have hτn (ω : Ω) : τ ω ≤ (n : ℝ≥0) := by
    have h := hτeq' ω
    exact_mod_cast (h.le.trans (min_le_right _ _))
  have hPaid (s : ℝ≥0) (ω : Ω) :
      D s ω ≤ dPaid s ω ∧ dPaid s ω ≤ rightLimit D s ω := by
    dsimp [dPaid]
    split_ifs <;> exact
      ⟨by first | exact le_rfl | exact dividendStrategy_le_rightLimit D hDstrat ω s,
       by first | exact le_rfl | exact dividendStrategy_le_rightLimit D hDstrat ω s⟩
  have hPaid0 (s : ℝ≥0) (ω : Ω) : 0 ≤ dPaid s ω :=
    (dividendStrategy_path_nonneg D hDstrat ω s).trans (hPaid s ω).1
  have hPaidMono (ω : Ω) : Monotone (fun s => dPaid s ω) := by
    intro s t hst
    rcases lt_or_eq_of_le hst with h | rfl
    · exact (hPaid s ω).2.trans
        ((avram_jump6_B_original_strict_precontact_rightLimit_le_later_dividend_20261119
          X x C D hD hDstrat ω s t h).trans (hPaid t ω).1)
    · exact le_rfl
  have hGrid (m : ℕ) (ω : Ω) (i : ℕ) :
      g m i ω ≤ g m (i+1) ω ∧
      (g m (i+1) ω : ℝ) - (g m i ω : ℝ) ≤ (Δ m : ℝ) :=
    avram_b250_original_ruinclipped_true_physical_stopped_cell_width_and_clock_monotone
      n m (τ ω) i
  let e (m : ℕ) (ω : Ω) (i : ℕ) := E (g m i ω)
  let d (m : ℕ) (ω : Ω) (i : ℕ) := dPaid (g m i ω) ω
  let k (m : ℕ) (ω : Ω) (i : ℕ) := e m ω i - e m ω (i+1)
  let A (m : ℕ) (ω : Ω) (i : ℕ) := Y (g m (i+1) ω) ω
  let B (m : ℕ) (ω : Ω) (i : ℕ) :=
    x + X.X (g m (i+1) ω) ω - d m ω i
  have hGap (m : ℕ) (ω : Ω) :
      Gap m ω = ∑ i ∈ Finset.range (m+1), k m ω i * (V (B m ω i) - V (A m ω i)) := by
    dsimp [Gap, Source, Frozen, cell, e, k, A, B, d, Y]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hk (m : ℕ) (ω : Ω) (i : ℕ) :
      0 ≤ k m ω i ∧ k m ω i ≤ q * (Δ m : ℝ) := by
    have h := hGrid m ω i
    have hst : (g m i ω : ℝ) ≤ (g m (i+1) ω : ℝ) := NNReal.coe_le_coe.mpr h.1
    have hwidth : (g m (i+1) ω : ℝ) - (g m i ω : ℝ) ≤ (Δ m : ℝ) := h.2
    have h₁ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hst hq.le))
    have h₂ := avram_p4_d_dividend_original_nonnegative_discount_exp_lipschitz
      q (g m i ω : ℝ) (g m (i+1) ω : ℝ) hq.le (NNReal.coe_nonneg _) hst
    change 0 ≤ E (g m i ω) - E (g m (i+1) ω) ∧ _
    dsimp [E] at *
    constructor
    · linarith
    · exact (sub_le_iff_le_add.mpr (by linarith : _ ≤ _)).trans
        (mul_le_mul_of_nonneg_left hwidth hq.le)
  have hksum (m : ℕ) (ω : Ω) : (∑ i ∈ Finset.range (m+1), k m ω i) ≤ 1 := by
    have htel := Finset.sum_range_sub (e m ω) (m+1)
    have hsum : (∑ i ∈ Finset.range (m+1), k m ω i) =
        e m ω 0 - e m ω (m+1) := by
      simp only [k, Finset.sum_sub_distrib] at *
      linarith
    rw [hsum]
    have h0 : e m ω 0 ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hq.le (NNReal.coe_nonneg _)))
    have h1 : 0 ≤ e m ω (m+1) := (Real.exp_pos _).le
    linarith
  have hdd (m : ℕ) (ω : Ω) (i : ℕ) : 0 ≤ d m ω (i+1) - d m ω i :=
    sub_nonneg.mpr (hPaidMono ω (hGrid m ω i).1)
  have hBA (m : ℕ) (ω : Ω) (i : ℕ) :
      B m ω i - A m ω i = d m ω (i+1) - d m ω i := by
    dsimp [B, A, Y, d]
    ring
  have hApos (m : ℕ) (ω : Ω) (i : ℕ) (hi : g m (i+1) ω < τ ω) :
      0 ≤ A m ω i := by
    have h : (g m (i+1) ω : ℝ≥0∞) < ruinTime X x D ω := by
      have hlt : (g m (i+1) ω : ℝ≥0∞) < (τ ω : ℝ≥0∞) := by exact_mod_cast hi
      exact hlt.trans_le ((hτeq' ω).le.trans (min_le_left _ _))
    simpa [A, Y, dPaid, h] using
      postPaymentReserve_nonnegative_strictly_before_ruin X x D hDstrat ω _ h
  let H (m : ℕ) (ω : Ω) (i : ℕ) : ℝ := if g m i ω < τ ω then 0 else 1
  have hH (m : ℕ) (ω : Ω) (i : ℕ) :
      0 ≤ H m ω (i+1) - H m ω i := by
    have h := (hGrid m ω i).1
    by_cases hnext : g m (i+1) ω < τ ω
    · have hprev := h.trans_lt hnext
      simp [H, hprev, hnext]
    · by_cases hprev : g m i ω < τ ω <;> simp [H, hprev, hnext]
  have hcharge (m : ℕ) (ω : Ω) (i : ℕ) :
      k m ω i * (if A m ω i < 0 ∧ 0 ≤ B m ω i then w 0 else 0) ≤
      q * (Δ m : ℝ) * w 0 * (H m ω (i+1) - H m ω i) := by
    by_cases hc : A m ω i < 0 ∧ 0 ≤ B m ω i
    · rw [if_pos hc]
      have ht : ¬ g m (i+1) ω < τ ω :=
        fun h => (not_lt_of_ge (hApos m ω i h)) hc.1
      by_cases hs : g m i ω < τ ω
      · simp [H, hs, ht]
        exact mul_le_mul_of_nonneg_right (hk m ω i).2 hw0
      · have hEq : g m i ω = g m (i+1) ω := by
          have h₁ : g m i ω = τ ω := le_antisymm (min_le_right _ _) (le_of_not_gt hs)
          have h₂ : g m (i+1) ω = τ ω :=
            le_antisymm (min_le_right _ _) (le_of_not_gt ht)
          rw [h₁, h₂]
        simp [k, e, hEq, H, hs, ht]
    · rw [if_neg hc, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hq.le (NNReal.coe_nonneg _)) hw0) (hH m ω i)
  have hPath (η : ℝ) (hη : 0 < η) : ∃ L : ℝ, 0 ≤ L ∧ ∀ m ω,
      Gap m ω ≤ η + q * (Δ m : ℝ) * (L * rightLimit D (n : ℝ≥0) ω + w 0) := by
    obtain ⟨L, hL, hscalar⟩ := gap_scalar w C.toReal ENNReal.toReal_nonneg hw_cont hw_neg η hη
    refine ⟨L, hL, ?_⟩
    intro m ω
    have hs : ∀ i : ℕ, k m ω i * (V (B m ω i) - V (A m ω i)) ≤
        k m ω i * η + q * (Δ m : ℝ) * L * (d m ω (i+1)-d m ω i) +
        q * (Δ m : ℝ) * w 0 * (H m ω (i+1)-H m ω i) := by
      intro i
      have h := hscalar (A m ω i) (B m ω i) (by
        linarith [hBA m ω i, hdd m ω i])
      change V (B m ω i) - V (A m ω i) ≤ _ at h
      rw [hBA] at h
      have hh := mul_le_mul_of_nonneg_left h (hk m ω i).1
      have hd := mul_le_mul_of_nonneg_right (hk m ω i).2
        (mul_nonneg hL (hdd m ω i))
      have hc := hcharge m ω i
      calc
        _ ≤ k m ω i * (η + L * (d m ω (i+1) - d m ω i) +
            (if A m ω i < 0 ∧ 0 ≤ B m ω i then w 0 else 0)) := hh
        _ = k m ω i * η + k m ω i * (L * (d m ω (i+1)-d m ω i)) +
            k m ω i * (if A m ω i < 0 ∧ 0 ≤ B m ω i then w 0 else 0) := by ring
        _ ≤ _ := by
          rw [mul_assoc (q * (Δ m : ℝ)) L]
          linarith
    have hdend : d m ω (m+1) - d m ω 0 ≤ rightLimit D (n : ℝ≥0) ω := by
      have hh := (hPaid (g m (m+1) ω) ω).2.trans
        (avram_wave3_03_dividendStrategy_rightLimit_monotone D hDstrat ω
          ((min_le_right _ _).trans (hτn ω)))
      have h0 := hPaid0 (g m 0 ω) ω
      change d m ω (m+1) ≤ _ at hh
      change 0 ≤ d m ω 0 at h0
      linarith
    have hHend : H m ω (m+1) - H m ω 0 ≤ 1 := by
      dsimp [H]
      split_ifs <;> linarith
    have hqd : 0 ≤ q * (Δ m : ℝ) := mul_nonneg hq.le (NNReal.coe_nonneg _)
    rw [hGap]
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1), (k m ω i * η +
          q * (Δ m : ℝ) * L * (d m ω (i+1)-d m ω i) +
          q * (Δ m : ℝ) * w 0 * (H m ω (i+1)-H m ω i)) :=
        Finset.sum_le_sum (fun i _ => hs i)
      _ = (∑ i ∈ Finset.range (m+1), k m ω i) * η +
          q * (Δ m : ℝ) * L * (d m ω (m+1)-d m ω 0) +
          q * (Δ m : ℝ) * w 0 * (H m ω (m+1)-H m ω 0) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_range_sub]
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right (hksum m ω) hη.le
        have h2 := mul_le_mul_of_nonneg_left hdend (mul_nonneg hqd hL)
        have h3 := mul_le_mul_of_nonneg_left hHend (mul_nonneg hqd hw0)
        calc
          _ ≤ 1*η + q*(Δ m : ℝ)*L*rightLimit D (n : ℝ≥0) ω +
              q*(Δ m : ℝ)*w 0*1 := add_le_add (add_le_add h1 h2) h3
          _ = _ := by ring
  let Pos : ℕ → Ω → ℝ := fun m ω => max (Gap m ω) 0
  have hΔ : Tendsto (fun m => (Δ m : ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (n : ℝ)
    simpa [Δ, NNReal.coe_div, div_eq_mul_inv, mul_assoc] using hh
  have hlim (ω : Ω) : Tendsto (fun m => Pos m ω) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Eventually.of_forall (fun m => ha.trans_le (le_max_right _ _))
    · intro a ha
      obtain ⟨L, hL, hh⟩ := hPath (a/2) (by positivity)
      have hsmall : Tendsto
          (fun m => q * (Δ m : ℝ) * (L * rightLimit D (n : ℝ≥0) ω + w 0))
          atTop (𝓝 0) := by
        simpa using (hΔ.const_mul q).mul_const (L * rightLimit D (n : ℝ≥0) ω + w 0)
      filter_upwards [(tendsto_order.mp hsmall).2 (a/2) (by positivity)] with m hm
      exact max_lt (lt_of_le_of_lt (hh m ω) (by linarith)) ha
  obtain ⟨K, hK, henv⟩ :=
    avram_p4_d_dividend_original_finite_cap_linear_extension_exponential_envelope_exists
      C hFinite w V hw_cont hw_neg (by intros; rfl)
  let dom : Ω → ℝ := fun ω => (2*K*Real.exp x) * Real.exp (runningSup X (n : ℝ≥0) ω)
  have hdomI : Integrable dom P := by
    simpa [dom] using
      (avram_f6_original_UBV_alltheta_finitehorizon_runningSup_exp_integrable
        X hBV 1 (by norm_num) (n : ℝ≥0)).const_mul (2*K*Real.exp x)
  have hdom0 (ω : Ω) : 0 ≤ dom ω := by dsimp [dom]; positivity
  have hdom (m : ℕ) (ω : Ω) : ‖Pos m ω‖ ≤ dom ω := by
    let M := K * Real.exp (x + runningSup X (n : ℝ≥0) ω)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hbound (s t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) :
        ‖V (x + X.X t ω - dPaid s ω)‖ ≤ M := by
      have hSup := runningSup_monotone_and_path_le X ω
      have hh := (hSup.2 t).trans (hSup.1 ht)
      exact (henv _).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [hPaid0 s ω])) hK)
    have hcell (i : ℕ) : V (B m ω i) - V (A m ω i) ≤ 2*M := by
      have ht : g m (i+1) ω ≤ (n : ℝ≥0) := (min_le_right _ _).trans (hτn ω)
      have hb := hbound (g m i ω) (g m (i+1) ω) ht
      have ha := hbound (g m (i+1) ω) (g m (i+1) ω) ht
      change ‖V (B m ω i)‖ ≤ M at hb
      change ‖V (A m ω i)‖ ≤ M at ha
      rw [Real.norm_eq_abs] at ha hb
      linarith [(abs_le.mp hb).2, (abs_le.mp ha).1]
    have hG : Gap m ω ≤ dom ω := by
      rw [hGap]
      calc
        _ ≤ ∑ i ∈ Finset.range (m+1), k m ω i * (2*M) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hcell i) (hk m ω i).1)
        _ = (∑ i ∈ Finset.range (m+1), k m ω i) * (2*M) := by rw [Finset.sum_mul]
        _ ≤ 1 * (2*M) := mul_le_mul_of_nonneg_right (hksum m ω) (by positivity)
        _ = dom ω := by simp only [M, dom, Real.exp_add]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le hG (hdom0 ω)
  obtain ⟨N₀, hSrc⟩ :=
    avram_a07_finitecap_jump_clipped_driver_mesh_eventual_integrable
      X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite
  have hFrozen := avram_a07_original_finitecap_frozen_allmesh_integrable
    X hX hBV hν q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
    x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop hFinite
  have hGI (m : ℕ) (hm : N₀ ≤ m) : Integrable (Gap m) P :=
    (hSrc m hm).sub (hFrozen m)
  have hPosM (m : ℕ) (hm : N₀ ≤ m) : AEStronglyMeasurable (Pos m) P := by
    exact ((hGI m hm).aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hPosI (m : ℕ) (hm : N₀ ≤ m) : Integrable (Pos m) P :=
    hdomI.mono' (hPosM m hm) (Eventually.of_forall (hdom m))
  have hconv : Tendsto (fun m => ∫ ω, Pos m ω ∂P) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence
      (F := Pos) (f := fun _ => (0 : ℝ)) dom
      ((eventually_ge_atTop N₀).mono (fun m hm => hPosM m hm))
      (Eventually.of_forall (fun m => Eventually.of_forall (hdom m)))
      hdomI (Eventually.of_forall hlim)
    simpa using hh
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hconv).2 ε hε)
  refine ⟨max N N₀, fun m hm => ?_⟩
  have h₀ : N₀ ≤ m := (le_max_right _ _).trans hm
  exact (integral_mono (hGI m h₀) (hPosI m h₀)
    (fun ω => le_max_left _ _)).trans (hN m ((le_max_left _ _).trans hm)).le
