-- Prove2me | solution 1 for GlobalTheory.T.charpoly_monoidAlgebraLift_eq_of_charpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:53:25.93484+00:00
-- url     : https://prove2.me/submissions/0d6f528b-d63d-47a4-a7f3-aeac8702cb8f

import Mathlib
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEq
import Mathlib
import Definitions.hex_dd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement
import Theorems.hex_dd.hex_ec.Thm_GlobalTheory_charpoly_lift_eq_of_charpoly_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k G : Type} [Field k] [Monoid G] (n : ℕ) (ρ σ : G →* Matrix (Fin n) (Fin n) k), (∀ g, (ρ g).charpoly = (σ g).charpoly) → ∀ a : MonoidAlgebra k G, (MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G ρ a).charpoly = (MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G σ a).charpoly := by
  first | exact @GlobalTheory.charpoly_lift_eq_of_charpoly_eq | exact GlobalTheory.charpoly_lift_eq_of_charpoly_eq | (intros; apply GlobalTheory.charpoly_lift_eq_of_charpoly_eq <;> assumption)
end _root_.GlobalTheory.T
