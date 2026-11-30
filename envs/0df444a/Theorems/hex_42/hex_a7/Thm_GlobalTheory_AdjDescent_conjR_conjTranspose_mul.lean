-- Prove2me | Theorems.hex_42.hex_a7.Thm_GlobalTheory_AdjDescent_conjR_conjTranspose_mul
-- name    : GlobalTheory.AdjDescent.conjR_conjTranspose_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:45.79255+00:00
-- url     : https://prove2.me/theorems/42a7a517-de7a-5392-9a4b-ec53abc356ea
-- title:
--   Adj Descent: conj R conj Transpose mul
-- statement:
--   The Adj Descent construction uses the conj R conj Transpose mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointIntertwinerDiscreteSeriesDescends.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointIntertwinerDiscreteSeriesDescends.lean#L20-L24

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescends
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open Matrix
open GlobalTheory GlobalTheory.AdjDescent

theorem GlobalTheory.AdjDescent.conjR_conjTranspose_mul {p q : ℕ} (Z : Mat p q) : (conjR Z)ᴴ * Jm p q = -(Jm p q * Z) := by sorry
