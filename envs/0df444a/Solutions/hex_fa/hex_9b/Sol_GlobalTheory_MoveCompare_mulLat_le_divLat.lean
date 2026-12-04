-- Prove2me | solution 1 for GlobalTheory.MoveCompare.mulLat_le_divLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:55:08.300599+00:00
-- url     : https://prove2.me/submissions/3a44f6c9-2c27-4835-a3ae-60670b116de3

import Mathlib
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_d4.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MovementLaw
import Definitions.hex_f5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StepBoxIffStepSuppDeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MoveCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.MoveCompare
theorem _root_.solution {H : Type} [AddCommGroup H] [Module (𝓞 E) H] (cA cB : ℕ) (M : Submodule (𝓞 E) H) :
    mulLat cB M ≤ divLat cA M := by
  rintro _ ⟨z, hz, rfl⟩
  exact M.smul_mem _ (M.smul_mem _ hz)
end GlobalTheory.MoveCompare
