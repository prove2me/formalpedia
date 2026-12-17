-- Prove2me | Theorems.hex_2e.hex_97.Thm_GlobalTheory_modelHodgeGram_blocks
-- name    : GlobalTheory.modelHodgeGram_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:48:31.521203+00:00
-- url     : https://prove2.me/theorems/2e977dbd-4308-5c02-93b5-6decec326c07
-- title:
--   Global Theory: model Hodge Gram blocks
-- statement:
--   The Global Theory construction uses the model Hodge Gram blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L51-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L51-L83

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_92.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotient
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
open GlobalTheory.ModelHodgeBlocks

theorem GlobalTheory.modelHodgeGram_blocks : ∀ {p q : ℕ} (Z : Matrix (Fin p) (Fin q) ℂ), (1 - Zᴴ * Z).PosDef →
    (1 - Z.map (starRingEnd ℂ) * Zᵀ).PosDef ∧ (1 - Zᵀ * Z.map (starRingEnd ℂ)).PosDef ∧
    GlobalTheory.HermFrame.quotGram (modelHodgeGram Z) = (1 - Z.map (starRingEnd ℂ) * Zᵀ)⁻¹ ∧
    -GlobalTheory.HermFrame.subGram (modelHodgeGram Z) = 1 - Zᵀ * Z.map (starRingEnd ℂ) := by sorry
