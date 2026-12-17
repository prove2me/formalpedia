-- Prove2me | Theorems.hex_3d.hex_7c.Thm_GlobalTheory_CurvInterp_HodgeConj_star_mem_ball
-- name    : GlobalTheory.CurvInterp.HodgeConj.star_mem_ball
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:13:27.154039+00:00
-- url     : https://prove2.me/theorems/3d7c2f71-e617-5059-a45e-0c4f1c6c2f94
-- title:
--   Hodge Conj: star mem ball
-- statement:
--   The Hodge Conj construction uses the star mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLocalConjOfNotGood.lean#L35-L37

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeSmoothConj
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_70.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGood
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
open Matrix Filter Topology Asymptotics
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp GlobalTheory.CurvInterp.HodgeConj

theorem GlobalTheory.CurvInterp.HodgeConj.star_mem_ball {e : ℕ} {ρ : ℝ} {z : Fin e → ℂ} (hz : z ∈ Metric.ball (0 : Fin e → ℂ) ρ) :
    star z ∈ Metric.ball (0 : Fin e → ℂ) ρ := by sorry
