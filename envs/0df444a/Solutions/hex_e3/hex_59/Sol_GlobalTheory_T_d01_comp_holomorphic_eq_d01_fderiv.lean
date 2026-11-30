-- Prove2me | solution 1 for GlobalTheory.T.d01_comp_holomorphic_eq_d01_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:45.828025+00:00
-- url     : https://prove2.me/submissions/db83a7e3-67b6-4511-8466-1427095e4d70

import Mathlib
import Definitions.hex_ff.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMap
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_36.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMapStatement
import Theorems.hex_db.hex_30.Thm_GlobalTheory_DbarChain_d01_comp_holomorphic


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
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] (φ : E' → E) (H : E → ℂ) (b v : E'), DifferentiableAt ℂ φ b → DifferentiableAt ℝ H (φ b) → d01 (fun c => H (φ c)) b v = d01 H (φ b) (fderiv ℂ φ b v) := by
  first | exact @GlobalTheory.DbarChain.d01_comp_holomorphic | exact GlobalTheory.DbarChain.d01_comp_holomorphic | (intros; apply GlobalTheory.DbarChain.d01_comp_holomorphic <;> assumption)
end _root_.GlobalTheory.T
