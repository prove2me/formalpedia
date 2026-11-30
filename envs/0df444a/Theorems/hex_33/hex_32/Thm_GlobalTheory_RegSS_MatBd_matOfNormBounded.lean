-- Prove2me | Theorems.hex_33.hex_32.Thm_GlobalTheory_RegSS_MatBd_matOfNormBounded
-- name    : GlobalTheory.RegSS.MatBd.matOfNormBounded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:05:23.322299+00:00
-- url     : https://prove2.me/theorems/333291df-46a2-4e7c-9783-54ae76580aba
-- title:
--   Mat Bd: mat Of Norm Bounded
-- statement:
--   The Mat Bd construction uses the mat Of Norm Bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CentraliserPointsBoundedOfNormOneBounded.lean#L75-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CentraliserPointsBoundedOfNormOneBounded.lean#L75-L98

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_6c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentraliserPointsBoundedOfNormOneBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.MatBd
variable {F E : Type} [Field F] [CommRing E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.RegSS.MatBd.matOfNormBounded : MatOfNormBounded := by sorry
