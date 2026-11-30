-- Prove2me | Theorems.hex_31.hex_45.Thm_GlobalTheory_LeviSliceGA_affA_one
-- name    : GlobalTheory.LeviSliceGA.affA_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:10.674731+00:00
-- url     : https://prove2.me/theorems/3145844a-08f8-5616-9d20-afafe5f9fec2
-- title:
--   Levi Slice GA: aff A one
-- statement:
--   The Levi Slice GA construction uses the aff A one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSliceSmoothAndMatrixUnitAction.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSliceSmoothAndMatrixUnitAction.lean#L66-L69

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

theorem GlobalTheory.LeviSliceGA.affA_one (hr : r ≤ a) : affA hr (oneL E (a - r)) = oneL E a := by sorry
