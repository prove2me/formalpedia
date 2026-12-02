-- Prove2me | Theorems.hex_45.hex_93.Thm_GlobalTheory_MinorFrame_colSub_eq_detChar_smul_of_mem_inv
-- name    : GlobalTheory.MinorFrame.colSub_eq_detChar_smul_of_mem_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:13:19.674184+00:00
-- url     : https://prove2.me/theorems/459380c5-c8bf-5358-8128-0dcc61b9deac
-- title:
--   Minor Frame: col Sub eq det Char smul of mem inv
-- statement:
--   The Minor Frame construction uses the col Sub eq det Char smul of mem inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColSubEqDetCharSmulOfMemInv.lean#L38-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColSubEqDetCharSmulOfMemInv.lean#L38-L63

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSubEqDetCharSmulOfMemInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open GlobalTheory GlobalTheory.MinorFrame
open MvPolynomial
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.MinorFrame.colSub_eq_detChar_smul_of_mem_inv {a d : ℕ} (n : ι → ℕ) (P : Pol ι d a) (hP : P ∈ inv a d n)
    (g : ι → Matrix (Fin a) (Fin a) ℂ) : colSub g P = detChar n g • P := by sorry
