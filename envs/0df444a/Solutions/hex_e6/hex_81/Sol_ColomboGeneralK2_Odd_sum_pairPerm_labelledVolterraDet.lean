-- Prove2me | solution 1 for ColomboGeneralK2.Odd.sum_pairPerm_labelledVolterraDet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:36.873833+00:00
-- url     : https://prove2.me/submissions/25fd5a89-d8ed-4b0c-8002-25166324f809

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_a8.hex_9a.Thm_ColomboGeneralK2_Odd_labelledVolterraDet_eq
import Theorems.hex_07.hex_f1.Thm_ColomboGeneralK2_Odd_splitDet_pairPerm
import Theorems.hex_e2.hex_a0.Thm_ColomboGeneralK2_Odd_sum_perm_leftSteps
import Theorems.hex_93.hex_39.Thm_ColomboGeneralK2_Odd_sum_perm_rightSteps

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u a b : Fin m → Real) :
    (∑ g : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        labelledVolterraDet q x s u (g.1 • a) (g.2 • b)) =
      splitDet q x a b * leftStepDet a s * rightStepDet u b := by
  rw [Fintype.sum_prod_type]
  simp_rw [labelledVolterraDet_eq, splitDet_pairPerm]
  calc
    (∑ σ : Equiv.Perm (Fin m),
        ∑ τ : Equiv.Perm (Fin m),
          ((((σ.sign : Int) : Real) * ((τ.sign : Int) : Real)) *
              splitDet q x a b *
              ∏ j, strictStep ((σ • a) j) (s j)) *
            ∏ j, strictStep (u j) ((τ • b) j)) =
        ∑ σ : Equiv.Perm (Fin m),
          (((σ.sign : Int) : Real) * splitDet q x a b *
              ∏ j, strictStep ((σ • a) j) (s j)) *
            (∑ τ : Equiv.Perm (Fin m),
              ((τ.sign : Int) : Real) *
                ∏ j, strictStep (u j) ((τ • b) j)) := by
      apply Fintype.sum_congr
      intro σ
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro τ
      ring
    _ = (∑ σ : Equiv.Perm (Fin m),
          ((σ.sign : Int) : Real) * splitDet q x a b *
            ∏ j, strictStep ((σ • a) j) (s j)) *
        (∑ τ : Equiv.Perm (Fin m),
          ((τ.sign : Int) : Real) *
            ∏ j, strictStep (u j) ((τ • b) j)) := by
      rw [Finset.sum_mul]
    _ = splitDet q x a b *
          (∑ σ : Equiv.Perm (Fin m),
            ((σ.sign : Int) : Real) *
              ∏ j, strictStep ((σ • a) j) (s j)) *
        (∑ τ : Equiv.Perm (Fin m),
          ((τ.sign : Int) : Real) *
            ∏ j, strictStep (u j) ((τ • b) j)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Fintype.sum_congr
      intro σ
      ring
    _ = _ := by rw [sum_perm_leftSteps, sum_perm_rightSteps]
end ColomboGeneralK2.Odd
