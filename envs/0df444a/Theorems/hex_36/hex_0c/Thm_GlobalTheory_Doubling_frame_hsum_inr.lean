-- Prove2me | Theorems.hex_36.hex_0c.Thm_GlobalTheory_Doubling_frame_hsum_inr
-- name    : GlobalTheory.Doubling.frame_hsum_inr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:13:46.390877+00:00
-- url     : https://prove2.me/theorems/360c54bf-4ea1-5168-8e3e-909fdd5e51d9
-- title:
--   Doubling: frame hsum inr
-- statement:
--   The Doubling construction uses the frame hsum inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsGLSubmatrix.lean#L68-L70

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemSiegelOfIffRightAct
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open NumberField Matrix Formalism.BasicNotions Formalism.UG GlobalTheory.AdelicU
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Doubling.frame_hsum_inr (V W : HSpace E) (i : Fin W.rank) :
    (hsum V W).frame (finSumFinEquiv (.inr i)) = (0, W.frame i) := by sorry
