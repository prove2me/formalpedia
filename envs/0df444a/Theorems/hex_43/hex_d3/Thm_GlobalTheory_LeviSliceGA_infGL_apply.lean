-- Prove2me | Theorems.hex_43.hex_d3.Thm_GlobalTheory_LeviSliceGA_infGL_apply
-- name    : GlobalTheory.LeviSliceGA.infGL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:13.509129+00:00
-- url     : https://prove2.me/theorems/43d3323d-db3e-5dab-9abc-60790470db25
-- title:
--   Levi Slice GA: inf GL apply
-- statement:
--   The Levi Slice GA construction uses the inf GL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSliceSmoothAndMatrixUnitAction.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSliceSmoothAndMatrixUnitAction.lean#L43-L45

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_e3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSliceSmoothAndMatrixUnitAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.LeviSliceGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.LeviSliceGA.infGL_apply {n : ℕ} (g : GL (Fin n) (Cinf E)) (i j : Fin n) :
    (infGL E n g : Matrix (Fin n) (Fin n) (Ad E)) i j = (1 : Matrix (Fin n) (Fin n) (Ad E)) i j -
      sInf E ((1 : Matrix (Fin n) (Fin n) (Cinf E)) i j) + sInf E ((g : Matrix (Fin n) (Fin n) (Cinf E)) i j) := by sorry
