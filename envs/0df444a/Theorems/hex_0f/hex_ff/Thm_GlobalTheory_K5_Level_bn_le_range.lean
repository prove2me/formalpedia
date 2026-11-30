-- Prove2me | Theorems.hex_0f.hex_ff.Thm_GlobalTheory_K5_Level_bn_le_range
-- name    : GlobalTheory.K5.Level.bn_le_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:13:58.799528+00:00
-- url     : https://prove2.me/theorems/0fff8d2e-8800-5062-a941-cdff5614b450
-- title:
--   Level: bn le range
-- statement:
--   The Level construction uses the bn le range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOfMemAdjoin.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOfMemAdjoin.lean#L55-L60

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

theorem GlobalTheory.K5.Level.bn_le_range (T : Tower p Ω) (n : ℕ) (ι : On p n →ₐ[O0 p] Ω) (h : IsEmb T n ι) :
    Bn T n ≤ ι.range := by sorry
