-- Prove2me | Theorems.hex_2e.hex_fe.Thm_GlobalTheory_OrbDesc_NSum_exists_conj
-- name    : GlobalTheory.OrbDesc.NSum.exists_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:18.951563+00:00
-- url     : https://prove2.me/theorems/2efe72a3-7505-59a7-ab34-292c757c5b58
-- title:
--   NSum: exists conj
-- statement:
--   The NSum construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L205-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumUnipotentConjEqZeroOfConstantTermZero.lean#L205-L246

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}

theorem GlobalTheory.OrbDesc.NSum.exists_conj (e : ι ≃ Fin a ⊕ Fin b) (γ : GL ι K) (hγ : γ ∈ blockPar e)
    (hsep : (γ : Matrix ι ι K).charpoly.Separable) :
    ∃ Φ : (Fin a → Fin b → K) ≃ₗ[K] (Fin a → Fin b → K),
      ∀ X, (uGL e X)⁻¹ * γ * uGL e X = γ * uGL e (Φ X) := by sorry
