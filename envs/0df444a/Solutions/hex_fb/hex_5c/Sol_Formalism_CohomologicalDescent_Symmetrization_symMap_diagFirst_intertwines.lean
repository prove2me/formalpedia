-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_diagFirst_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:35.877718+00:00
-- url     : https://prove2.me/submissions/c84afe6d-6f93-44c1-841a-813ffe0c6726

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_ac.hex_d9.Thm_Formalism_CohomologicalDescent_Symmetrization_diagFirst_lowering_commutator
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
import Theorems.hex_bd.hex_06.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_diagFirst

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : ∀ (n : ℕ) (α β : P) (z : Tens R P S.W n),
    S.E (Sum.inl α) (Sum.inl β) (S.mu n z) = S.mu n (diagX k S.w α β z) := by
  intro n
  induction n with
  | zero =>
    intro α β z
    rw [symMap_zero_eq_default, symMap_zero_eq_default, S.scal α β _ (z default).2]
    by_cases h : α = β <;> simp [diagX, h]
  | succ n ih =>
    intro α β z
    rw [symMap_succ_eq_sum_contract S n 0 z, symMap_succ_eq_sum_contract S n 0 (diagX k S.w α β z), map_sum]
    have hv : ∀ v : R × P, S.f v (S.mu n (contr k 0 v (diagX k S.w α β z))) =
        S.f v (S.mu n (diagX k S.w α β (contr k 0 v z))) -
          (if v.2 = β then S.f v (S.mu n (contr k 0 (v.1, α) z)) else 0) := by
      intro v
      rw [contract_zero_diagFirst]
      split_ifs <;> simp
    simp_rw [diagFirst_lowering_commutator, ih, hv, Finset.sum_sub_distrib]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
end Formalism.CohomologicalDescent.Symmetrization
