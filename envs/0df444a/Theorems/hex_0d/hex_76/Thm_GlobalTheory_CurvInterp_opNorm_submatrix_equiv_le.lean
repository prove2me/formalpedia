-- Prove2me | Theorems.hex_0d.hex_76.Thm_GlobalTheory_CurvInterp_opNorm_submatrix_equiv_le
-- name    : GlobalTheory.CurvInterp.opNorm_submatrix_equiv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:57:52.775745+00:00
-- url     : https://prove2.me/theorems/0d762362-e83f-506b-be3f-55bb78f7e6ae
-- title:
--   Curv Interp: op Norm submatrix equiv le
-- statement:
--   The Curv Interp construction uses the op Norm submatrix equiv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L126-L133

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CurvInterp.opNorm_submatrix_equiv_le {K : Matrix n n ℂ} (hK : K.PosDef) (e : n ≃ n)
    (T : Matrix n n ℂ) : opNorm (K.submatrix e e) (K.submatrix e e) (T.submatrix e e) ≤ opNorm K K T := by sorry
