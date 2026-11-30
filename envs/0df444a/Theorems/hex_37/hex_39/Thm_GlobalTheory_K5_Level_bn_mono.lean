-- Prove2me | Theorems.hex_37.hex_39.Thm_GlobalTheory_K5_Level_bn_mono
-- name    : GlobalTheory.K5.Level.bn_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:13:43.109776+00:00
-- url     : https://prove2.me/theorems/37399494-5914-507f-9d69-4778e8842be2
-- title:
--   Level: bn mono
-- statement:
--   The Level construction uses the bn mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOfMemAdjoin.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOfMemAdjoin.lean#L26-L27

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_13.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOfMemAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Level
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.Level.bn_mono (T : Tower p Ω) : Monotone (Bn T) := by sorry
