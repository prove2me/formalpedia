-- Prove2me | Theorems.hex_2c.hex_57.Thm_GlobalTheory_CasimirOrder_htTrace_mul_comm
-- name    : GlobalTheory.CasimirOrder.htTrace_mul_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:35.121132+00:00
-- url     : https://prove2.me/theorems/2c5798a6-db6f-5a98-9b23-85f17e87083d
-- title:
--   Casimir Order: ht Trace mul comm
-- statement:
--   The Casimir Order construction uses the ht Trace mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanningPosDefRelationHarrisTaylorOrder.lean#L163-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanningPosDefRelationHarrisTaylorOrder.lean#L163-L169

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiFor
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
import Definitions.hex_75.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCompPosOfAdjoint
import Definitions.hex_6a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementCentralStatement
import Definitions.hex_e0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementMulPosStatement
import Definitions.hex_80.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningPosDefRelationHarrisTaylorOrder
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.CasimirOrder
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CasimirOrder.htTrace_mul_comm (D : Datum p) (a b : D.O) : htTrace D (a * b) = htTrace D (b * a) := by sorry
