-- Prove2me | Theorems.hex_23.hex_e3.Thm_GlobalTheory_Shin_BlockPar_det_eq
-- name    : GlobalTheory.Shin.BlockPar.det_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:06:21.28469+00:00
-- url     : https://prove2.me/theorems/23e33207-05d2-452b-a308-4ef69b4e5140
-- title:
--   Block Par: det eq
-- statement:
--   The Block Par construction uses the det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockParabolicSubgroupLeviProjection.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockParabolicSubgroupLeviProjection.lean#L63-L67

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_19.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.BlockPar
variable {F : Type} [Field F] {a b : ℕ}

theorem GlobalTheory.Shin.BlockPar.det_eq {M : Matrix (Fin (a + b)) (Fin (a + b)) F} (h : (sm M).toBlocks₂₁ = 0) :
    M.det = (tl a M).det * (br a b M).det := by sorry
