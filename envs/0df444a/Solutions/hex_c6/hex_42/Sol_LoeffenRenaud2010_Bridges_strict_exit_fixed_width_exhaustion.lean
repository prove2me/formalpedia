-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.strict_exit_fixed_width_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:57:55.963301+00:00
-- url     : https://prove2.me/submissions/0a1485c4-ec5d-49d6-a682-24387a89dad7

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hlate : ∀ w (t : ℝ≥0), ∀ᶠ x in (atTop : Filter ℝ),
      (t : WithTop ℝ≥0) ≤ tauMinus (shifted X x) 0 w)
    (q a : ℝ) (hq : 0 ≤ q) :
    Monotone (fun x : ℝ => upBeforeDownExpectation P X q x (x + a)) ∧
    Tendsto (fun x : ℝ => upBeforeDownExpectation P X q x (x + a)) atTop
      (𝓝 (∫ w, discountedAt q (tauPlus X a w) ∂P)) := by
  let T (w : Ω) : ℝ≥0∞ := (tauPlus X a w : ℝ≥0∞)
  let L (x : ℝ) (w : Ω) : ℝ≥0∞ := (tauMinus (shifted X x) 0 w : ℝ≥0∞)
  let V (w : Ω) := discountedAt q (tauPlus X a w)
  let F (x : ℝ) (w : Ω) := if T w < L x w then V w else 0
  have hU (x : ℝ) (w : Ω) : tauPlus (shifted X x) (x + a) w = tauPlus X a w := by
    unfold tauPlus
    congr 1
    ext z
    constructor <;> rintro ⟨u, hu, huz, H⟩ <;> refine ⟨u,hu,huz,?_⟩
    · change x + a < x + X u w at H
      linarith
    · change x + a < x + X u w
      linarith
  have hEq (x : ℝ) : upBeforeDownExpectation P X q x (x+a) = ∫ w, F x w ∂P := by
    unfold upBeforeDownExpectation
    congr 1
    funext w
    rw [hU]
    rfl
  have hT : Measurable T := (strict_passage_extended_clocks_measurable X a hm hr).1
  have hL (x : ℝ) : Measurable (L x) :=
    (strict_passage_extended_clocks_measurable (shifted X x) 0
      (fun t => measurable_const.add (hm t))
      (fun w t => continuousWithinAt_const.add (hr w t))).2
  have hVeq : V = fun w => if T w = ⊤ then 0 else Real.exp (-q*(T w).toReal) := by
    funext w
    unfold V T
    cases tauPlus X a w with
    | top =>
      change 0 = (if (⊤ : ℝ≥0∞) = ⊤ then 0 else _)
      simp
    | coe t =>
      change Real.exp (-q*(t : ℝ)) = (if (t : ℝ≥0∞) = ⊤ then 0 else _)
      simp
  have hVm : Measurable V := by
    rw [hVeq]
    exact Measurable.ite (hT (measurableSet_singleton _)) measurable_const
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hT).const_mul (-q)))
  have hVn (w : Ω) : 0 ≤ V w := by rw [hVeq]; dsimp only; split_ifs <;> positivity
  have hVb (w : Ω) : V w ≤ 1 := by
    rw [hVeq]
    dsimp only
    split_ifs
    · norm_num
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg)
  have hFm (x : ℝ) : Measurable (F x) :=
    Measurable.ite (measurableSet_lt hT (hL x)) hVm measurable_const
  have hFb (x : ℝ) (w : Ω) : ‖F x w‖ ≤ 1 := by
    unfold F
    split_ifs
    · simpa [Real.norm_eq_abs,abs_of_nonneg (hVn w)] using hVb w
    · norm_num
  have hFint (x : ℝ) : Integrable (F x) P :=
    (integrable_const (1 : ℝ)).mono' (hFm x).aestronglyMeasurable (ae_of_all _ (hFb x))
  constructor
  · intro x y hxy
    change upBeforeDownExpectation P X q x (x+a) ≤ upBeforeDownExpectation P X q y (y+a)
    rw [hEq,hEq]
    apply integral_mono (hFint x) (hFint y)
    intro w
    have H : L x w ≤ L y w := by
      unfold L tauMinus
      apply sInf_le_sInf
      rintro _ ⟨u, hu, huz, H⟩
      refine ⟨u,hu,huz,?_⟩
      change y + X u w < 0 at H
      change x + X u w < 0
      linarith
    unfold F
    by_cases h : T w < L x w
    · rw [if_pos h, if_pos (h.trans_le H)]
    · rw [if_neg h]
      split_ifs <;> [exact hVn w; exact le_rfl]
  · have hlim : Tendsto (fun x : ℝ => ∫ w, F x w ∂P) atTop (𝓝 (∫ w, V w ∂P)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun x => (hFm x).aestronglyMeasurable)
        (Eventually.of_forall fun x => ae_of_all _ (hFb x)) (integrable_const _)
      refine ae_of_all _ ?_
      intro w
      apply tendsto_const_nhds.congr'
      cases h : tauPlus X a w with
      | top =>
          exact Eventually.of_forall (fun x => by
            simp [F, T, V, h, discountedAt])
      | coe t =>
          filter_upwards [hlate w (t + 1)] with x hx
          symm
          unfold F
          rw [if_pos]
          change tauPlus X a w < tauMinus (shifted X x) 0 w
          rw [h]
          exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by simp)) hx
    exact hlim.congr' (Eventually.of_forall fun x => (hEq x).symm)
