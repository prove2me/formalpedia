-- Prove2me | Theorems.hex_40.hex_c5.Thm_GlobalTheory_ModelHodgeBlocks_modelHodgeGram_eq_fromBlocks
-- name    : GlobalTheory.ModelHodgeBlocks.modelHodgeGram_eq_fromBlocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:32:37.134414+00:00
-- url     : https://prove2.me/theorems/40c557cc-365c-500d-b7ce-13164924b61b
-- title:
--   Model Hodge Blocks: model Hodge Gram eq from Blocks
-- statement:
--   The Model Hodge Blocks construction uses the model Hodge Gram eq from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramPosDefQuotient.lean#L14-L17

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_92.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotient
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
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
open GlobalTheory GlobalTheory.ModelHodgeBlocks

theorem GlobalTheory.ModelHodgeBlocks.modelHodgeGram_eq_fromBlocks {p q : ℕ} (Z : Matrix (Fin p) (Fin q) ℂ) :
    modelHodgeGram Z = fromBlocks (-1 + Zᵀ * Z.map (starRingEnd ℂ)) Zᵀ (Z.map (starRingEnd ℂ)) 1 := by sorry
