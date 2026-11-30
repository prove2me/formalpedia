-- Prove2me | solution 1 for GlobalTheory.T.horizontal_lift_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:57:57.864037+00:00
-- url     : https://prove2.me/submissions/7989adf0-6f30-4b82-a41b-5e426414174f

import Mathlib
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullback
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_ee.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullbackStatement
import Theorems.hex_f8.hex_38.Thm_GlobalTheory_TorsionForm_HorChain_hor_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (φ : E' → E) (P : Pt E' g) (v : E'), DifferentiableAt ℂ φ P.1 → (∀ i j, DifferentiableAt ℂ (fun b => τ b i j) (φ P.1)) → hor (τ ∘ φ) P v = (v, (hor τ (φ P.1, P.2) (fderiv ℂ φ P.1 v)).2) := by
  first | exact @GlobalTheory.TorsionForm.HorChain.hor_comp | exact GlobalTheory.TorsionForm.HorChain.hor_comp | (intros; apply GlobalTheory.TorsionForm.HorChain.hor_comp <;> assumption)
end _root_.GlobalTheory.T
