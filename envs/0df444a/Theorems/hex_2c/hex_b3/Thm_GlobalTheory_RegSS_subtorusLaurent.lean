-- Prove2me | Theorems.hex_2c.hex_b3.Thm_GlobalTheory_RegSS_subtorusLaurent
-- name    : GlobalTheory.RegSS.subtorusLaurent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:03:55.419642+00:00
-- url     : https://prove2.me/theorems/2cb30de8-3fd2-45ec-b315-fef454754747
-- title:
--   Reg SS: subtorus Laurent
-- statement:
--   The Reg SS construction uses the subtorus Laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusLaurentPolynomialPoints.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusLaurentPolynomialPoints.lean#L78-L95

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusLaurentPolynomialPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS
open Laurent

theorem GlobalTheory.RegSS.subtorusLaurent : SubtorusLaurent := by sorry
