-- Prove2me | Theorems.hex_44.hex_8c.Thm_GlobalTheory_CurvInterp_opNorm_dualRev_le
-- name    : GlobalTheory.CurvInterp.opNorm_dualRev_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:43.309531+00:00
-- url     : https://prove2.me/theorems/448cf2f5-62e8-506a-a50a-82cd52e3cf1d
-- title:
--   Curv Interp: op Norm dual Rev le
-- statement:
--   The Curv Interp construction uses the op Norm dual Rev le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L146-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L146-L157

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {q : ℕ}

theorem GlobalTheory.CurvInterp.opNorm_dualRev_le {M : Matrix (Fin q) (Fin q) ℂ} (hM : M.PosDef)
    (T : Matrix (Fin q) (Fin q) ℂ) :
    opNorm (dualRev M) (dualRev M) ((-Tᵀ).submatrix Fin.rev Fin.rev) ≤ opNorm M M T := by sorry
