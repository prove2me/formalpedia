-- Prove2me | Theorems.hex_10.hex_33.Thm_GlobalTheory_CurvInterp_form_dualGram_star_self
-- name    : GlobalTheory.CurvInterp.form_dualGram_star_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:58:40.915643+00:00
-- url     : https://prove2.me/theorems/10334cec-72cd-59af-a2cf-ebdc0cc6a92d
-- title:
--   Curv Interp: form dual Gram star self
-- statement:
--   The Curv Interp construction uses the form dual Gram star self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L27-L30

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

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

theorem GlobalTheory.CurvInterp.form_dualGram_star_self {M : Matrix n n ℂ} (hH : M.IsHermitian) (hM : IsUnit M.det)
    (y : n → ℂ) : form (dualGram M) (star (Mᵀ *ᵥ y)) (star (Mᵀ *ᵥ y)) = form M y y := by sorry
