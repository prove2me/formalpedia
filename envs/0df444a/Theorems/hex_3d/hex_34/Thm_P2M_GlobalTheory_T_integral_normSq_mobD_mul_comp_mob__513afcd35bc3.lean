-- Prove2me | Theorems.hex_3d.hex_34.Thm_P2M_GlobalTheory_T_integral_normSq_mobD_mul_comp_mob__513afcd35bc3
-- name    : P2M_GlobalTheory_T_integral_normSq_mobD_mul_comp_mob__513afcd35bc3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:56:06.125238+00:00
-- url     : https://prove2.me/theorems/3d3458c6-8b20-4bdb-a6fa-461980c20a6c
-- title:
--   P2 M Global Theory T integral norm Sq mob D mul comp mob  513afcd35bc3: P2 M Global Theory T integral norm Sq mob D mul comp mob  513afcd35bc3
-- statement:
--   The P2 M Global Theory T integral norm Sq mob D mul comp mob  513afcd35bc3 construction uses the P2 M Global Theory T integral norm Sq mob D mul comp mob  513afcd35bc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntegralNormSqMobDMulCompMobStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntegralNormSqMobDMulCompMobStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralNormSqMobDMulCompMob
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralNormSqMobDMulCompMobStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_integral_normSq_mobD_mul_comp_mob__513afcd35bc3 : ∀ (g : Matrix (Fin 2) (Fin 2) ℂ), IsUnit g.det → ∀ f : ℂ → ℝ, ∫ a : ℂ, Complex.normSq (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobD g a) * f (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob g a) = ∫ b : ℂ, f b := by sorry

alias «GlobalTheory».«T».«integral_normSq_mobD_mul_comp_mob'» := P2M_GlobalTheory_T_integral_normSq_mobD_mul_comp_mob__513afcd35bc3
