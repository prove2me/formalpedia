-- Prove2me | Theorems.hex_43.hex_f4.Thm_GlobalTheory_CurvInterp_gnorm_dualGram_star
-- name    : GlobalTheory.CurvInterp.gnorm_dualGram_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:12:40.623194+00:00
-- url     : https://prove2.me/theorems/43f4d887-ac9a-51d1-9a0e-912f7cfa0710
-- title:
--   Curv Interp: gnorm dual Gram star
-- statement:
--   The Curv Interp construction uses the gnorm dual Gram star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L32-L34

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CurvInterp.gnorm_dualGram_star {M : Matrix n n ℂ} (hH : M.IsHermitian) (hM : IsUnit M.det)
    (y : n → ℂ) : gnorm (dualGram M) (star (Mᵀ *ᵥ y)) = gnorm M y := by sorry
