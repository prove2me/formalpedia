-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.commute_C_permSecond_jucysMurphyPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:57.441256+00:00
-- url     : https://prove2.me/submissions/5de2771f-f88a-4b9c-8b6a-d155ebb22d12

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b8.hex_3c.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_mul
import Theorems.hex_78.hex_b7.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_one
import Theorems.hex_5b.hex_0b.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_mul_jucysMurphy_eq_sub_one
import Theorems.hex_5a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_adjacent_commute_jucysMurphy_far
import Theorems.hex_90.hex_2e.Thm_Formalism_CohomologicalDescent_Symmetrization_XComm_of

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h1 : SymCommAbstract) (h2 : JMCommAbstract) (k R P M : Type) [CommRing k] [AddCommGroup M]
    [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R] (EM : R → R → Module.End k M) (hEM : GlRel EM)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Commute (C (permY k σ)) (AApoly k EM n : (Module.End k (Tens R P M n))[X]) := by
  cases n with
  | zero =>
    have : σ = 1 := Subsingleton.elim _ _
    subst this
    rw [permSecond_one, C_1]
    exact Commute.one_left _
  | succ m =>
    induction σ using Submonoid.dense_induction (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ)
      (Equiv.Perm.mclosure_swap_castSucc_succ m) with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hj : i.castSucc.val + 1 < m + 1 := by simp
      have hs : i.succ = ⟨i.castSucc.val + 1, hj⟩ := Fin.ext (by simp)
      show Commute (C (permY k (Equiv.swap i.castSucc i.succ))) _
      rw [hs]
      exact h1 _ (m + 1) (xJM k EM) _ i.castSucc hj (XComm_of h2 k R P M EM hEM (m + 1))
        (by rw [← permOnTensor_mul, Equiv.swap_mul_self, permSecond_one])
        (swap_mul_jucysMurphy_eq_sub_one k EM _ hj) (fun l a b => swap_adjacent_commute_jucysMurphy_far k EM _ hj l a b)
    | one =>
      rw [permSecond_one, C_1]
      exact Commute.one_left _
    | mul x y hx hy =>
      rw [permOnTensor_mul, C_mul]
      exact hx.mul_left hy
end Formalism.CohomologicalDescent.Symmetrization
