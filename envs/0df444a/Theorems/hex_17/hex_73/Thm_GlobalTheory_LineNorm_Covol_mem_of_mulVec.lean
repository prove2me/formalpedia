-- Prove2me | Theorems.hex_17.hex_73.Thm_GlobalTheory_LineNorm_Covol_mem_of_mulVec
-- name    : GlobalTheory.LineNorm.Covol.mem_of_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:06:05.949162+00:00
-- url     : https://prove2.me/theorems/1773119a-0498-5c0f-853b-81e4dca4f5db
-- title:
--   Covol: mem of mul Vec
-- statement:
--   The Covol construction uses the mem of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuccessiveMinimaPositiveNorms.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuccessiveMinimaPositiveNorms.lean#L60-L65

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Theorems.hex_b5.hex_61.Thm_GlobalTheory_FlagEmb_GradedNorm_mem_of_mulVec
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LineNorm
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Covol
open Matrix

theorem GlobalTheory.LineNorm.Covol.mem_of_mulVec {C : Type} [Field C] (W : ValuationSubring C) {J : Type} {n : ℕ} (ι : Fin n → J)
    (u : Matrix J (Fin n) C) (huW : ∀ i j, u i j ∈ W)
    (hu0 : ∀ i j : Fin n, i < j → u (ι i) j = 0) (hu1 : ∀ i, u (ι i) i = 1) (y : Fin n → C)
    (hy : ∀ s, (u *ᵥ y) s ∈ W) (i : Fin n) : y i ∈ W := by sorry
