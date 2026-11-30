-- Prove2me | Theorems.hex_21.hex_ae.Thm_GlobalTheory_KZ_LevelOneFrac_exists_denom_finset
-- name    : GlobalTheory.KZ.LevelOneFrac.exists_denom_finset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:23:50.545404+00:00
-- url     : https://prove2.me/theorems/21ae67a1-845b-5ed2-96f0-ccd1ba38e7dd
-- title:
--   Level One Frac: exists denom finset
-- statement:
--   The Level One Frac construction uses the exists denom finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L173-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L173-L186

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.LevelOneFrac.exists_denom_finset (X : Tower Ω ε) (s : Finset X.K) (hs : ∀ c ∈ s, c ∈ IntermediateField.adjoin Ω {X.jK}) :
    ∃ d ∈ Algebra.adjoin Ω {X.jK}, d ≠ 0 ∧ ∀ c ∈ s, d * c ∈ Algebra.adjoin Ω {X.jK} := by sorry
