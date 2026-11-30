-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.coeff_list_prod_X_sub_C_apply_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:34:29.772494+00:00
-- url     : https://prove2.me/submissions/86c42001-159a-4e7b-a946-cf25bb0615f6

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_0a.hex_76.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_succ_X_sub_C_mul_alt
import Theorems.hex_fb.hex_7f.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_zero_X_sub_C_mul_alt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {K Y : Type*} [CommRing K] [AddCommGroup Y] [Module K Y] (z : Y) :
    ∀ (n : ℕ) (x : Fin n → Module.End K Y) (c : Fin n → ℤ), (∀ j, x j z = (c j : K) • z) → ∀ a,
    (List.ofFn fun j => (X - C (x j) : (Module.End K Y)[X])).prod.coeff a z =
      (((List.ofFn fun j => (X - C (c j) : ℤ[X])).prod.coeff a : ℤ) : K) • z := by
  intro n
  induction n with
  | zero =>
    intro x c _ a
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, List.prod_nil, coeff_one, coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    intro x c h a
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have ih' := ih (fun j => x j.succ) (fun j => c j.succ) (fun j => h j.succ)
    rcases a with _ | a
    · rw [coeff_zero_X_sub_C_mul_alt, coeff_zero_X_sub_C_mul_alt, LinearMap.neg_apply, Module.End.mul_apply, ih' 0, map_smul, h 0, smul_smul]
      push_cast
      rw [neg_smul, mul_comm]
    · rw [coeff_succ_X_sub_C_mul_alt, coeff_succ_X_sub_C_mul_alt, LinearMap.sub_apply, Module.End.mul_apply, ih' a, ih' (a + 1), map_smul, h 0,
        smul_smul]
      push_cast
      rw [sub_smul, mul_comm]
end Formalism.CohomologicalDescent.BinaryFormsExample
