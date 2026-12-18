-- Prove2me | Theorems.hex_2d.hex_42.Thm_GlobalTheory_TriFrame_matNorm_succ_of_blockTri
-- name    : GlobalTheory.TriFrame.matNorm_succ_of_blockTri
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:59.78948+00:00
-- url     : https://prove2.me/theorems/2d4222c8-9e9f-5d87-b9ae-1d7e83d4a2dc
-- title:
--   Tri Frame: mat Norm succ of block Tri
-- statement:
--   The Tri Frame construction uses the mat Norm succ of block Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormBlockReduction.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixNormBlockReduction.lean#L9-L35

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_e1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormBlockReduction
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TriFrame
set_option autoImplicit false
open GlobalTheory GlobalTheory.TriFrame

theorem GlobalTheory.TriFrame.matNorm_succ_of_blockTri {C : Type} [NormedField C] {r : ℕ} (N : Matrix (Fin (r+1)) (Fin (r+1)) C)
    (h0 : N 0 0 ≠ 0) (hcol : ∀ l : Fin r, N l.succ 0 = 0) (i : Fin r) :
    matNorm N i.succ = matNorm (N.submatrix Fin.succ Fin.succ) i := by sorry
