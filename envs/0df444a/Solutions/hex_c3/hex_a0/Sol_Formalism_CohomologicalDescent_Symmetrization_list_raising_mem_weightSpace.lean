-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.list_raising_mem_weightSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:12.392051+00:00
-- url     : https://prove2.me/submissions/8d6fb4ea-7e45-47e6-a6a3-c81fddabe5ca

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_02.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_weightOfMultiset_cons
import Theorems.hex_89.hex_99.Thm_Formalism_CohomologicalDescent_Symmetrization_weightOfMultiset_eq_sum_roots
import Theorems.hex_c9.hex_2f.Thm_Formalism_CohomologicalDescent_Symmetrization_gl_generator_shifts_weight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (S : HidaSetting k V P R) (l : List (R × P)) (ν : P ⊕ R → ℤ) (v : V) (hv : v ∈ S.wt ν) :
    (l.map S.e).prod v ∈ S.wt (ν + weightOfMultiset (l : Multiset (R × P))) := by
  induction l with
  | nil => simpa [weightOfMultiset_eq_sum_roots] using hv
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ← Multiset.cons_coe, weightOfMultiset_cons]
    have h := gl_generator_shifts_weight S _ (Sum.inl x.2) (Sum.inr x.1) _ ih
    have e : ν + (letterRoot x + weightOfMultiset (l : Multiset (R × P))) =
        ν + weightOfMultiset (l : Multiset (R × P)) + Pi.single (Sum.inl x.2) 1 - Pi.single (Sum.inr x.1) 1 := by
      unfold letterRoot; abel
    rw [e]
    exact h
end Formalism.CohomologicalDescent.Symmetrization
