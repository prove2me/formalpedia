-- Prove2me | Theorems.hex_1d.hex_fb.Thm_GlobalTheory_RatWeilOp_hasOp_levi
-- name    : GlobalTheory.RatWeilOp.hasOp_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:55:43.239652+00:00
-- url     : https://prove2.me/theorems/1dfb43ba-bf49-5fbc-a595-df51a954498a
-- title:
--   Rat Weil Op: has Op levi
-- statement:
--   The Rat Weil Op construction uses the has Op levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L190-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L190-L212

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
open scoped Classical

theorem GlobalTheory.RatWeilOp.hasOp_levi (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ) (κ : Type) [Fintype κ] [DecidableEq κ]
    (g h : Matrix κ κ F) (hg : gᵀ * h = 1) : HasOp ψ (Matrix.fromBlocks g 0 0 h) := by sorry
