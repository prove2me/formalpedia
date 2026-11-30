-- Prove2me | Theorems.hex_0d.hex_87.Thm_GlobalTheory_FockLie_omAct_single
-- name    : GlobalTheory.FockLie.omAct_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:48:09.257354+00:00
-- url     : https://prove2.me/theorems/0d8749b7-b39f-450e-a3d0-d16c064e7e5b
-- title:
--   Fock Lie: om Act single
-- statement:
--   The Fock Lie construction uses the om Act single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockQuadraticActionMapLieBracket.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockQuadraticActionMapLieBracket.lean#L47-L50

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivPderivCommFock
import Definitions.hex_a2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.FockLie

theorem GlobalTheory.FockLie.omAct_single {p q r s : ℕ} (i j : Ln p q r s) (x : ℂ) :
    omAct p q r s (Matrix.single i j x) = x • omE i j := by sorry
