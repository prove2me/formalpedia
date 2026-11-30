-- Prove2me | Theorems.hex_41.hex_93.Thm_GlobalTheory_PDivGroup_exists_mulPow_fibreRank_eq
-- name    : GlobalTheory.PDivGroup.exists_mulPow_fibreRank_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:20.816073+00:00
-- url     : https://prove2.me/theorems/4193cdeb-cda3-5096-b0f2-1f2be0701c1a
-- title:
--   PDiv Group: exists mul Pow fibre Rank eq
-- statement:
--   The PDiv Group construction uses the exists mul Pow fibre Rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulPowFibreRankEqPDivGroup.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulPowFibreRankEqPDivGroup.lean#L11-L38

import Mathlib
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulPowFibreRankEqPDivGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.exists_mulPow_fibreRank_eq (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O]
    (G : PDivGroup p O) (k m : ℕ) :
    ∃ (r : G.A (k + m) →ₐc[O] G.A k) (μ : G.A k →ₐc[O] G.A (k + m)), Function.Surjective r ∧
      RingHom.ker r = torsionIdeal O (G.A (k + m)) (p ^ k) ∧
      (∀ a, μ (r a) = mulBy O (G.A (k + m)) (p ^ m) a) ∧
      ∀ q, fibreRank (μ : G.A k →ₐ[O] G.A (k + m)).toLinearMap q = fibreDim (G.A k) q := by sorry
