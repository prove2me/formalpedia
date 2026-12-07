-- Prove2me | Theorems.hex_0a.hex_13.Thm_GlobalTheory_CxForm_DelForm_sum_coord_smul_coordVec
-- name    : GlobalTheory.CxForm.DelForm.sum_coord_smul_coordVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:22:52.40948+00:00
-- url     : https://prove2.me/theorems/0a1334b8-43fc-591c-8d40-2872d5eb3841
-- title:
--   Del Form: sum coord smul coord Vec
-- statement:
--   The Del Form construction uses the sum coord smul coord Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDifferentialOneFormCompHolomorphic.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDifferentialOneFormCompHolomorphic.lean#L18-L20

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDifferentialOneFormCompHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)

theorem GlobalTheory.CxForm.DelForm.sum_coord_smul_coordVec {n : ℕ} (w : V n) : ∑ b, w b • coordVec b = w := by sorry
