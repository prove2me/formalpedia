-- Prove2me | solution 1 for rogozinActualCoupledSystemV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:37:15.090652+00:00
-- url     : https://prove2.me/submissions/65885e42-abcd-4282-b3f4-31e133fb28fe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_3d.hex_d1.Thm_rogozinPositiveExitSubprobabilitiesV1
import Theorems.hex_64.hex_17.Thm_rogozinFinitePassagePartitionV1
import Theorems.hex_4b.hex_91.Thm_rogozinOppositeFirstPassageKernelV1
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07
open Set Kyprianou.Ch07

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)

    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega)))
    (hOne :
    (∀ x y : Real, x ≤ 1 → 0 ≤ y →
       P {omega | let tau := firstUpOfOne X x omega
         tau ≠ ⊤ ∧
         x + X (tau.untopD 0) omega ≤ 1 + y} =
         (if x = 1 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * rho) (y / (1 - x))))) ∧
     (∀ x y : Real, 0 ≤ x → 0 ≤ y →
       P {omega | let tau := firstDownOfZero X x omega
         tau ≠ ⊤ ∧
         -(x + X (tau.untopD 0) omega) ≤ y} =
         (if x = 0 then (1 : ENNReal) else
           ENNReal.ofReal (rogozinPhi (alpha * (1 - rho)) (y / x))))) :
    let r : Real → Measure Real := upperExitOvershootLaw P X
    let l : Real → Measure Real := lowerExitOvershootLaw P X
    let validExitPair : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x : Real, 0 < x → x < 1 →
        R x Set.univ ≤ 1 ∧ L x Set.univ ≤ 1 ∧
        R x (Set.Iic 0) = 0 ∧ L x (Set.Iic 0) = 0
    let eqSystem : (Real → Measure Real) →
      (Real → Measure Real) → Prop := fun R L =>
      ∀ x y : Real, 0 < x → x < 1 → 0 ≤ y →
        ((R x (Set.Iic y)).toReal =
          rogozinPhi (alpha * rho) (y / (1 - x)) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (alpha * rho) (y / (1 + z)) ∂(L x)) ∧
        ((L x (Set.Iic y)).toReal =
          rogozinPhi (alpha * (1 - rho)) (y / x) -
            ∫ z : Real in Set.Ioi 0,
              rogozinPhi (alpha * (1 - rho)) (y / (1 + z)) ∂(R x))
    validExitPair r l ∧ eqSystem r l := by

  dsimp only
  have hValid := rogozinPositiveExitSubprobabilitiesV1 P X (alpha*rho) (alpha*(1-rho))
    hExitLawMeasurability hOne.1 hOne.2
  refine ⟨hValid, ?_⟩
  intro x y hx hx1 hy
  obtain ⟨hR, hL, _, _⟩ := hValid x hx hx1
  obtain ⟨hUS, hDS⟩ := rogozinFinitePassagePartitionV1 P X hX hExitLawMeasurability x y hx hx1
  obtain ⟨hPhi, hCross⟩ := rogozinOppositeFirstPassageKernelV1 P X alpha rho hX hExitLawMeasurability hOne
  obtain ⟨hUC,hDC⟩ := hCross x y hx hx1 hy
  have hUR : upperExitOvershootLaw P X x (Iic y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ (Iic y))).trans hR)
  have hUL : lowerExitOvershootLaw P X x (Iic y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ (Iic y))).trans hL)
  rw [hOne.1 x y hx1.le hy, if_neg hx1.ne] at hUS
  rw [hOne.2 x y hx.le hy, if_neg hx.ne'] at hDS
  have eu := congrArg ENNReal.toReal hUS
  have ed := congrArg ENNReal.toReal hDS
  rw [ENNReal.toReal_ofReal (hPhi _).1, ENNReal.toReal_add hUR (measure_ne_top _ _), hUC] at eu
  rw [ENNReal.toReal_ofReal (hPhi _).2, ENNReal.toReal_add hUL (measure_ne_top _ _), hDC] at ed
  exact ⟨eq_sub_iff_add_eq.mpr eu.symm, eq_sub_iff_add_eq.mpr ed.symm⟩
