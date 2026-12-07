-- Prove2me | Theorems.hex_13.hex_3c.Thm_GlobalTheory_HtDiff_abs_finsum_mem_sub_le
-- name    : GlobalTheory.HtDiff.abs_finsum_mem_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:21.902349+00:00
-- url     : https://prove2.me/theorems/133ca692-e9a9-5547-ba5d-921bd25a5223
-- title:
--   Ht Diff: abs finsum mem sub le
-- statement:
--   The Ht Diff construction uses the abs finsum mem sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreen.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreen.lean#L34-L44

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.HtDiff

theorem GlobalTheory.HtDiff.abs_finsum_mem_sub_le {Z : Type} (p : Z → Prop) (hp : Finite {z // p z}) (φ₁ φ₂ : Z → ℝ) (b : ℝ)
    (hb : ∀ z, |φ₁ z - φ₂ z| ≤ b) :
    |(∑ᶠ (z) (_ : p z), φ₁ z) - ∑ᶠ (z) (_ : p z), φ₂ z| ≤ (Nat.card {z // p z} : ℝ) * b := by sorry
