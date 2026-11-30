-- Prove2me | Theorems.hex_2c.hex_5e.Thm_GlobalTheory_K5_OkBasis_finite_values
-- name    : GlobalTheory.K5.OkBasis.finite_values
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:22.632163+00:00
-- url     : https://prove2.me/theorems/2c5e5ad3-3957-5223-a2bf-1aeb89dd9dbe
-- title:
--   Ok Basis: finite values
-- statement:
--   The Ok Basis construction uses the finite values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L135-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L135-L161

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable [Algebra ℚ_[p] L]
variable [FiniteDimensional ℚ_[p] L]

theorem GlobalTheory.K5.OkBasis.finite_values (hφ : ∀ z, v (fromInt p L z) ≤ 1) (h0 : 0 < v (p : L)) (h1 : v (p : L) < 1) :
    {γ : ℝ≥0 | (∃ x, v x = γ) ∧ v (p : L) < γ ∧ γ ≤ 1}.Finite := by sorry
