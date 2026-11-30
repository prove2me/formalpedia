-- Prove2me | Theorems.hex_2e.hex_6d.Thm_GlobalTheory_LKMid_generalLinearGroup_det_injective_GL_one
-- name    : GlobalTheory.LKMid.generalLinearGroup_det_injective_GL_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:27.372309+00:00
-- url     : https://prove2.me/theorems/2e6d2065-c093-5c86-a973-cc6b4ab2894c
-- title:
--   LKMid: general Linear Group det injective GL one
-- statement:
--   The LKMid construction uses the general Linear Group det injective GL one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormEqGLOneUnramified.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormEqGLOneUnramified.lean#L41-L48

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
import Definitions.hex_0a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.generalLinearGroup_det_injective_GL_one (R : Type) [CommRing R] :
    Function.Injective (Matrix.GeneralLinearGroup.det : GL (Fin 1) R →* Rˣ) := by sorry
