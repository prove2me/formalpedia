-- Prove2me | solution 1 for GlobalTheory.T.model_hodge_gram_hodge_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:07:01.442325+00:00
-- url     : https://prove2.me/submissions/f918db4f-85c2-42ec-afa0-6fd12590f51e

import Mathlib
import Definitions.hex_20.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrame
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_3f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrameStatement
import Theorems.hex_81.hex_c4.Thm_GlobalTheory_HodgeLocGeo_isHodgeFrame_model
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {p q : ℕ} (U : Set (ι → ℂ)) (Z : (ι → ℂ) → Matrix (Fin p) (Fin q) ℂ), IsOpen U → (∀ a b, DifferentiableOn ℂ (fun x => Z x a b) U) → (∀ x ∈ U, (1 - (Z x)ᴴ * Z x).PosDef) → GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram.IsHodgeFrame U (fun x => modelHodgeGram (Z x)) := by
  first | exact @GlobalTheory.HodgeLocGeo.isHodgeFrame_model | exact GlobalTheory.HodgeLocGeo.isHodgeFrame_model | (intros; apply GlobalTheory.HodgeLocGeo.isHodgeFrame_model <;> assumption)
end _root_.GlobalTheory.T
