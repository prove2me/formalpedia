-- Prove2me | Theorems.hex_1b.hex_56.Thm_GlobalTheory_CasimirOrder_exists_W_datum
-- name    : GlobalTheory.CasimirOrder.exists_W_datum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:05:09.183321+00:00
-- url     : https://prove2.me/theorems/1b56f9de-d616-5792-ab63-7b12b664c8aa
-- title:
--   Casimir Order: exists W datum
-- statement:
--   The Casimir Order construction uses the exists W datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanningPosDefRelationHarrisTaylorOrder.lean#L179-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanningPosDefRelationHarrisTaylorOrder.lean#L179-L203

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiFor
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
import Definitions.hex_75.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCompPosOfAdjoint
import Definitions.hex_6a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementCentralStatement
import Definitions.hex_e0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCasimirElementMulPosStatement
import Definitions.hex_80.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningPosDefRelationHarrisTaylorOrder
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.CasimirOrder.exists_W_datum (D : Datum p) : ∃ (r : ℕ) (x : Module.Basis (Fin r) ℤ D.O) (W : Matrix (Fin r) (Fin r) ℤ)
    (d : ℕ), ((W + W.transpose).map (Int.cast : ℤ → ℝ)).PosDef ∧ 0 < d ∧
      ∑ i, ∑ j, W i j • (htStar D (x i) * x j) = (d : D.O) := by sorry
