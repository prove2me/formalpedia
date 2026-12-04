-- Prove2me | Theorems.hex_3b.hex_cb.Thm_GlobalTheory_ScalarPoin_norm_det_of_isUpq
-- name    : GlobalTheory.ScalarPoin.norm_det_of_isUpq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:23:57.054504+00:00
-- url     : https://prove2.me/theorems/3bcb9c55-6a5c-5a29-9eca-9996634034a6
-- title:
--   Scalar Poin: norm det of is Upq
-- statement:
--   The Scalar Poin construction uses the norm det of is Upq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormScalarPoincareDetRatioLactLeOne.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormScalarPoincareDetRatioLactLeOne.lean#L28-L33

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_f8.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfA
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormScalarPoincareDetRatioLactLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin
open Matrix
noncomputable section

theorem GlobalTheory.ScalarPoin.norm_det_of_isUpq {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (h : IsUpq g) :
    ‖g.det‖ = 1 := by sorry
