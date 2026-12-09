-- Prove2me | Theorems.hex_0e.hex_aa.Thm_GlobalTheory_OrthFrames_hspace_gram_det_ne
-- name    : GlobalTheory.OrthFrames.hspace_gram_det_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:30:57.601996+00:00
-- url     : https://prove2.me/theorems/0eaae202-c965-56f7-a1a6-a06a9fa6d07c
-- title:
--   Orth Frames: hspace gram det ne
-- statement:
--   The Orth Frames construction uses the hspace gram det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixOfMassFrameDiagonal.lean#L118-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramMatrixOfMassFrameDiagonal.lean#L118-L134

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_36.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixOfMassFrameDiagonal
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.OrthFrames
open Matrix

theorem GlobalTheory.OrthFrames.hspace_gram_det_ne {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) :
    V.gram.det ≠ 0 := by sorry
