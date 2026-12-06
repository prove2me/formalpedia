-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianCandidateKinkV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:30:19.865268+00:00
-- url     : https://prove2.me/submissions/217f6988-e998-42c5-8636-b9eed6ba91c1

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_53.hex_56.Thm_Kyprianou_Ch08_StageB_clippedScalePrimitiveRightDerivativeV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

open Kyprianou.Ch09.B1

/-- The exact Russian candidate fits continuously and has the one-sided
derivative jump from Chapter 9. The boundary calculation only needs the
local scale function, not a verification theorem for the stopping problem. -/
theorem solution
    (q d z : ℝ) (W : ℝ → ℝ) (hq : 0 < q) (hd : 0 < d)
    (hWneg : ∀ u < 0, W u = 0)
    (hWcont : ContinuousOn W (Ici 0))
    (hW0 : W 0 = 1 / d) :
    let v := fun x : ℝ => Real.exp x * scaleZ q W (z - x)
    ContinuousAt v z ∧ DifferentiableWithinAt ℝ v (Iic z) z ∧
      DifferentiableWithinAt ℝ v (Ici z) z ∧
      derivWithin v (Iic z) z = derivWithin v (Ici z) z - q / d * Real.exp z ∧
      ¬ SmoothFitAt v z := by
  let v := fun x : ℝ => Real.exp x * scaleZ q W (z - x)
  change ContinuousAt v z ∧ DifferentiableWithinAt ℝ v (Iic z) z ∧
    DifferentiableWithinAt ℝ v (Ici z) z ∧
    derivWithin v (Iic z) z = derivWithin v (Ici z) z - q / d * Real.exp z ∧
    ¬ SmoothFitAt v z
  have hzero : scaleZ q W 0 = 1 := by simp [scaleZ]
  have hg : HasDerivWithinAt (fun x : ℝ => z - x) (-1) (Iic z) z := by
    simpa only [id_eq, neg_one_mul] using
      ((hasDerivAt_id z).const_sub z).hasDerivWithinAt (s := Iic z)
  have hm : MapsTo (fun x : ℝ => z - x) (Iic z) (Ici 0) :=
    fun _ hx => Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Iic.mp hx))
  have hG : HasDerivWithinAt
      (fun v : ℝ => ∫ u in (0 : ℝ)..max v 0, W u)
      (W 0) (Ici 0) ((fun x : ℝ => z - x) z) := by
    simpa using
      Kyprianou.Ch08.StageB.clippedScalePrimitiveRightDerivativeV1 W hWcont hWneg 0 0
  have hI : HasDerivWithinAt (fun x : ℝ => ∫ u in (0 : ℝ)..max (z-x) 0, W u)
      (-W 0) (Iic z) z := by
    simpa [Function.comp_def] using hG.comp z hg hm
  have hZ : HasDerivWithinAt (fun x : ℝ => scaleZ q W (z - x))
      (q * (-W 0)) (Iic z) z := by
    simpa [scaleZ, add_comm] using (hI.const_mul q).add_const 1
  have hL : HasDerivWithinAt v (Real.exp z - q / d * Real.exp z) (Iic z) z := by
    have h := ((Real.hasDerivAt_exp z).hasDerivWithinAt (s := Iic z)).fun_mul hZ
    apply h.congr_deriv
    rw [sub_self, hzero, hW0]
    simp only [one_div, mul_one, div_eq_mul_inv]
    ring
  have hR : HasDerivWithinAt v (Real.exp z) (Ici z) z := by
    apply (Real.hasDerivAt_exp z).hasDerivWithinAt.congr_of_mem _ (le_refl z)
    intro x hx
    have hz : max (z - x) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
    simp [v, scaleZ, hz]
  have hleft : derivWithin v (Iic z) z = Real.exp z - q / d * Real.exp z :=
    hL.derivWithin (uniqueDiffWithinAt_Iic z)
  have hright : derivWithin v (Ici z) z = Real.exp z :=
    hR.derivWithin (uniqueDiffWithinAt_Ici z)
  have hcont : ContinuousAt v z := by
    rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := z), continuousWithinAt_union]
    exact ⟨hL.continuousWithinAt, hR.continuousWithinAt⟩
  refine ⟨hcont, hL.differentiableWithinAt, hR.differentiableWithinAt,
    by rw [hleft, hright], ?_⟩
  intro hs
  have he := hs.2.2
  rw [hleft, hright] at he
  have hpos : 0 < q / d * Real.exp z := mul_pos (div_pos hq hd) (Real.exp_pos z)
  linarith

