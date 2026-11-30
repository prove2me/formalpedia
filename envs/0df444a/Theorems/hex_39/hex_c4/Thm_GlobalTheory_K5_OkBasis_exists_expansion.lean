-- Prove2me | Theorems.hex_39.hex_c4.Thm_GlobalTheory_K5_OkBasis_exists_expansion
-- name    : GlobalTheory.K5.OkBasis.exists_expansion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:49:21.081248+00:00
-- url     : https://prove2.me/theorems/39c4eae6-42ca-4577-bff5-c4b72d76d27e
-- title:
--   Ok Basis: exists expansion
-- statement:
--   The Ok Basis construction uses the exists expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L88-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralBasisOfIntegralAlgebraicElements.lean#L88-L109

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

theorem GlobalTheory.K5.OkBasis.exists_expansion (φ : ℤ_[p] →+* L) {F : ℕ} (κ : Fin F → L) {π : L} (hπ0 : 0 < v π)
    (hπ : ∀ x, v x < 1 → v x ≤ v π)
    (hκ : ∀ x, v x ≤ 1 → ∃ μ : Fin F → ℤ_[p], v (x - ∑ j, κ j * φ (μ j)) < 1) (m : ℕ) :
    ∀ x, v x ≤ 1 → ∃ (l : Fin F → Fin m → ℤ_[p]) (y : L), v y ≤ 1 ∧
      x = ∑ j, ∑ s : Fin m, κ j * π ^ (s : ℕ) * φ (l j s) + π ^ m * y := by sorry
