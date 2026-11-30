-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.intertwine_list_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:40:33.84028+00:00
-- url     : https://prove2.me/submissions/c288f4c1-c152-4fa3-a2aa-8c257e592fb8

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (φ : X →ₗ[k] Y) : ∀ (m : ℕ) (a : Fin m → Module.End k X) (b : Fin m → Module.End k Y),
    (∀ j x, φ (a j x) = b j (φ x)) → ∀ x, φ ((List.ofFn a).prod x) = (List.ofFn b).prod (φ x) := by
  intro m
  induction m with
  | zero => intro a b _ x; simp
  | succ m ih =>
    intro a b h x
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, h,
      ih _ _ (fun j x => h j.succ x)]
end Formalism.CohomologicalDescent.Symmetrization
