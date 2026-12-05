-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.reflectedWeakStrictFromScaleTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:55.170615+00:00
-- url     : https://prove2.me/submissions/4f345f2a-5eb5-417f-b3e9-1ab0b92824bf

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e3.hex_1b.Thm_Kyprianou_Ch08_StageB_monotoneDiscountLimitSqueezesClockPayoffV1
import Theorems.hex_76.hex_bc.Thm_Kyprianou_Ch08_StageB_positiveScalePrimitiveContinuousV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem discounted_one_measurable : Measurable (discountedAt 1 : WithTop ℝ≥0 → ℝ) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-1 * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    (measurable_const.mul (NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0))).exp
  have hEq : discountedAt 1 = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-1 * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

private theorem discount_bounds (t : WithTop ℝ≥0) : 0 ≤ discountedAt 1 t ∧ discountedAt 1 t ≤ 1 := by
  cases t with
  | top => simp [discountedAt]
  | coe u =>
    change 0 ≤ Real.exp (-1 * (u : ℝ)) ∧ Real.exp (-1 * (u : ℝ)) ≤ 1
    exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by simp)⟩

private theorem discount_strict_anti : StrictAnti (discountedAt 1 : WithTop ℝ≥0 → ℝ) := by
  intro s t h
  cases s with
  | top => exact (not_lt_of_ge le_top h).elim
  | coe s =>
    cases t with
    | top => exact Real.exp_pos _
    | coe t =>
      change Real.exp (-1 * (t : ℝ)) < Real.exp (-1 * (s : ℝ))
      have hh : (s : ℝ) < (t : ℝ) := by exact_mod_cast (WithTop.coe_lt_coe.mp h)
      apply Real.exp_lt_exp.mpr
      linarith

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ W : ℝ → ℝ) (hW : IsQScale ψ 1 W)
    (x c : ℝ) (hx : 0 < x) (hxc : x < c)
    (hmeas : ∀ b : ℝ, AEMeasurable (reflectedInfExit D.X (c-x) b) P)
    (htr : ∀ b : ℝ, c-x ≤ b → (Zscale 1 W b ≠ 0) ∧
      (∫ w, discountedAt 1 (reflectedInfExit D.X (c-x) b w) ∂P) =
          Zscale 1 W (c-x) / Zscale 1 W b) :
    ∀ᵐ w ∂P, tauWeakAbove (reflectAtInf D.X (c-x)) c w =
      reflectedInfExit D.X (c-x) c w := by
  let A := fun n : ℕ => c - (x/2) * (1 / ((n : ℝ)+1))
  let Y := reflectAtInf D.X (c-x)
  let f := fun n w => discountedAt 1 (reflectedInfExit D.X (c-x) (A n) w)
  let g := fun w => discountedAt 1 (reflectedInfExit D.X (c-x) c w)
  let j := fun w => discountedAt 1 (tauWeakAbove Y c w)
  have hfrac (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ)+1) ∧ 1 / ((n : ℝ)+1) ≤ 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    exact ⟨div_pos zero_lt_one (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩
  have hlo (n : ℕ) : c-x ≤ A n := by
    dsimp [A]
    linarith [mul_le_mul_of_nonneg_left (hfrac n).2 (half_pos hx).le]
  have hhi (n : ℕ) : A n < c := sub_lt_self _ (mul_pos (half_pos hx) (hfrac n).1)
  have hmon : Monotone A := by
    intro n m hnm
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (half_pos hx).le
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr hnm) 1
  have htlim : Tendsto A atTop (𝓝 c) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x/2)
    simpa only [A, mul_zero, sub_zero] using hh.const_sub c
  have hsMono (a b : ℝ) (hab : a ≤ b) (w : Ω) : tauPlus Y a w ≤ tauPlus Y b w := by
    apply le_sInf
    rintro _ ⟨u, hu, rfl, h⟩
    exact sInf_le ⟨u, hu, rfl, hab.trans_lt h⟩
  have hfAnti (w : Ω) : Antitone (fun n => f n w) :=
    fun _ _ h => discount_strict_anti.antitone (hsMono _ _ (hmon h) w)
  have hgj (w : Ω) : g w ≤ j w := by
    apply discount_strict_anti.antitone
    apply le_sInf
    rintro _ ⟨u, hu, rfl, h⟩
    exact sInf_le ⟨u, hu, rfl, h.le⟩
  have hjf (n : ℕ) (w : Ω) : j w ≤ f n w := by
    apply discount_strict_anti.antitone
    apply le_sInf
    rintro _ ⟨u, hu, rfl, h⟩
    exact sInf_le ⟨u, hu, rfl, (hhi n).trans_le h⟩
  have hc : 0 < c := hx.trans hxc
  obtain ⟨hUcont, _⟩ := positiveScalePrimitiveContinuousV1 W hW.2.2.2.1
    (fun x _ => hW.2.2.1 x) 1 1 zero_le_one zero_le_one
  have hZc : ContinuousOn (Zscale 1 W) (Ici 0) := by
    apply ((continuousOn_const (c := (1 : ℝ))).add (hUcont.sub hW.2.2.2.1)).congr
    intro y hy
    unfold Zscale
    simp only [Pi.add_apply, Pi.sub_apply, one_mul]
    ring
  have hZ := (hZc c hc.le).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨htlim, Eventually.of_forall fun n => (sub_nonneg.mpr hxc.le).trans (hlo n)⟩)
  have hLim : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, g w ∂P)) := by
    have hden : Zscale 1 W c ≠ 0 := (htr c (sub_le_self _ hx.le)).1
    have hEq (n : ℕ) : (∫ w, f n w ∂P) = Zscale 1 W (c-x) / Zscale 1 W (A n) := (htr (A n) (hlo n)).2
    simp only [hEq, show (∫ w, g w ∂P) = _ from (htr c (sub_le_self _ hx.le)).2]
    exact tendsto_const_nhds.div hZ hden
  have hAE := monotoneDiscountLimitSqueezesClockPayoffV1 P f g j
    (fun n => discounted_one_measurable.comp_aemeasurable (hmeas (A n)))
    (discounted_one_measurable.comp_aemeasurable (hmeas c)) hfAnti
    (fun n w => discount_bounds _) (fun w => (discount_bounds _).1) hgj hjf hLim
  exact hAE.mono (fun w h => discount_strict_anti.injective h)
