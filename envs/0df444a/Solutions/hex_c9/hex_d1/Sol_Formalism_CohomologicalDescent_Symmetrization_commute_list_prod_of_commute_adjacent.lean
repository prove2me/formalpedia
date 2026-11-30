-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.commute_list_prod_of_commute_adjacent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:45.803095+00:00
-- url     : https://prove2.me/submissions/a492ce8f-4c97-49a9-a66f-a5a31011284d

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {B : Type*} [Ring B] (c : B) : ∀ (n : ℕ) (y : Fin n → B) (j : ℕ) (hj : j + 1 < n),
    Commute c (y ⟨j, by omega⟩ * y ⟨j + 1, hj⟩) →
    (∀ l : Fin n, l.val ≠ j → l.val ≠ j + 1 → Commute c (y l)) →
    Commute c (List.ofFn y).prod := by
  intro n
  induction n with
  | zero => intro y j hj; omega
  | succ n ih =>
    intro y j hj h1 h2
    rw [List.ofFn_succ, List.prod_cons]
    cases j with
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
      refine Commute.mul_right h1 ?_
      apply Commute.list_prod_right
      intro b hb
      rw [List.mem_ofFn] at hb
      obtain ⟨i, rfl⟩ := hb
      exact h2 _ (by rw [Fin.val_succ, Fin.val_succ]; omega) (by rw [Fin.val_succ, Fin.val_succ]; omega)
    | succ j =>
      refine Commute.mul_right (h2 0 (by simp) (by simp)) ?_
      exact ih (fun i => y i.succ) j (by omega) h1
        (fun l hl1 hl2 => h2 l.succ (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega))
end Formalism.CohomologicalDescent.Symmetrization
