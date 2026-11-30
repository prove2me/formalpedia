-- Prove2me | Theorems.hex_2b.hex_ab.Thm_GlobalTheory_RatPointSum_norm_mixedEmbedding_nat_mul_le
-- name    : GlobalTheory.RatPointSum.norm_mixedEmbedding_nat_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:31:06.150551+00:00
-- url     : https://prove2.me/theorems/2bab933b-c628-540a-a94b-2bcbf3a2ccfd
-- title:
--   Rat Point Sum: norm mixed Embedding nat mul le
-- statement:
--   The Rat Point Sum construction uses the norm mixed Embedding nat mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean#L21-L28

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.RatPointSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatPointSum.norm_mixedEmbedding_nat_mul_le {κ : Type} [Fintype κ] (M : ℕ) (ξ : κ → F) :
    ‖(fun i => mixedEmbedding F ((M : F) * ξ i))‖ ≤ (M : ℝ) * ∑ i, ∑ w : InfinitePlace F, w (ξ i) := by sorry
