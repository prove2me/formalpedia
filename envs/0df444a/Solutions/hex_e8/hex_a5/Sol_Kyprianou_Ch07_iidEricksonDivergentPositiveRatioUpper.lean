-- Prove2me | solution 1 for Kyprianou.Ch07.iidEricksonDivergentPositiveRatioUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:02:22.817886+00:00
-- url     : https://prove2.me/submissions/b6af16dc-bad2-4c02-872a-9cd12ad1d95c

import Theorems.hex_01.hex_81.Thm_Kyprianou_Ch07_Bridges_iidDivergentRatioLargePositiveCrossings
import Theorems.hex_3f.hex_70.Thm_Kyprianou_Ch07_Bridges_iidNonnegativeInfiniteMeanStrongLaw
import Theorems.hex_c6.hex_cc.Thm_Kyprianou_Ch07_Bridges_repeatedLargePositiveCrossingsForceUnboundedAverages
import Theorems.hex_a3.hex_9d.Thm_Kyprianou_Ch07_Bridges_independentUpperAveragesTailZeroOne
import Mathlib
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution : IIDMarkEricksonUpperCriterion := by
  intro Omega _ P _ X hm hi hId hU hD
  let F := P.map (X 0)
  let Z (n : Nat) (w : Omega) := max 0 (-X n w)
  let G := P.map (Z 0)
  have hNegInt : (∫⁻ w,ENNReal.ofReal (-X 0 w) ∂P)=⊤ := by
    have hg : Measurable (fun z : Real => ENNReal.ofReal (-z)) := measurable_id.neg.ennreal_ofReal
    rw [← lintegral_map hg (hm 0)]
    exact hU.2
  have hNeg : 0 < P {w | X 0 w < 0} := by
    have hpos : 0 < ∫⁻ w,ENNReal.ofReal (-X 0 w) ∂P := by
      rw [hNegInt]
      exact bot_lt_top
    have hg : Measurable (fun w => ENNReal.ofReal (-X 0 w)) := (hm 0).neg.ennreal_ofReal
    rw [lintegral_pos_iff_support hg] at hpos
    have he : Function.support (fun w => ENNReal.ofReal (-X 0 w)) = {w | X 0 w < 0} := by
      ext w
      simp [Function.mem_support,ENNReal.ofReal_eq_zero]
    rwa [he] at hpos
  have hZ (n : Nat) : Measurable (Z n) := measurable_const.max (hm n).neg
  have hRatio : (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x /
      (∫⁻ z,ENNReal.ofReal (min z x) ∂G) ∂F)=⊤ := by
    have hEq (x : Real) : (∫⁻ z,ENNReal.ofReal (min z x) ∂G)=
        iidNegativeTruncatedMean F x := by
      have hg : Measurable (fun z : Real => ENNReal.ofReal (min z x)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.min measurable_const)
      have hg' : Measurable (fun z : Real => ENNReal.ofReal (min (max 0 (-z)) x)) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.max measurable_id.neg).min measurable_const)
      unfold iidNegativeTruncatedMean
      rw [lintegral_map hg (hZ 0),lintegral_map hg' (hm 0)]
    simp_rw [hEq]
    exact hD
  have hCross := Kyprianou.Ch07.Bridges.iidDivergentRatioLargePositiveCrossings
    P X hm hi hId hNeg hRatio
  have hZid (n : Nat) : P.map (Z n)=P.map (Z 0) := by
    let g (z : Real) := max 0 (-z)
    have hg : Measurable g := measurable_const.max measurable_id.neg
    change P.map (g ∘ X n)=P.map (g ∘ X 0)
    rw [← Measure.map_map hg (hm n),← Measure.map_map hg (hm 0),hId n]
  have hZinf : (∫⁻ w,ENNReal.ofReal (Z 0 w) ∂P)=⊤ := by
    have he (w : Omega) : ENNReal.ofReal (Z 0 w)=ENNReal.ofReal (-X 0 w) := by
      dsimp [Z]
      by_cases h : 0 ≤ -X 0 w
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h),ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
    simp_rw [he]
    exact hNegInt
  have hS := Kyprianou.Ch07.Bridges.iidNonnegativeInfiniteMeanStrongLaw P Z hZ
    (hi.comp (fun _ z => max 0 (-z)) (fun _ => measurable_const.max measurable_id.neg))
    hZid (fun _ _ => le_max_left _ _) hZinf
  have hPos : 0 < P {w | ∀ B : Real,∀ N : Nat,∃ n≥N,
      B < (n:Real)⁻¹*∑ k ∈ Finset.range n,X k w} := by
    apply (show (0 : ENNReal) < (1/4 : ENNReal)/5 by exact ENNReal.div_pos (by norm_num) (by norm_num)).trans_le
    apply hCross.trans
    apply measure_mono_ae
    filter_upwards [hS] with w hw hcross
    exact Kyprianou.Ch07.Bridges.repeatedLargePositiveCrossingsForceUnboundedAverages
      (fun n => X n w) hw hcross
  exact Kyprianou.Ch07.Bridges.independentUpperAveragesTailZeroOne P X hm hi hPos
