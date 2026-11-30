-- Prove2me | Theorems.hex_01.hex_59.Thm_P2M_LevelTowerAlt_Comparison__levi_shift_5fddcd41f0c6
-- name    : P2M_LevelTowerAlt_Comparison__levi_shift_5fddcd41f0c6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:47:03.892121+00:00
-- url     : https://prove2.me/theorems/01594e4f-7655-5804-a4a3-e3a6378fe458
-- title:
--   P2 M Level Tower Alt Comparison  levi shift 5fddcd41f0c6: P2 M Level Tower Alt Comparison  levi shift 5fddcd41f0c6
-- statement:
--   The P2 M Level Tower Alt Comparison  levi shift 5fddcd41f0c6 construction uses the P2 M Level Tower Alt Comparison  levi shift 5fddcd41f0c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LeviShift.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LeviShift.lean#L24-L31

import Mathlib
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_ae.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHoldsStatement
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_9b.hex_d0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_LevelTowerAlt_Comparison__levi_shift_5fddcd41f0c6 {F G : (Fin e → ℂ) → ℝ} {y : Fin e → ℂ} (hF : ContDiffAt ℝ 2 F y) (hG : ContDiffAt ℝ 2 G y) (a b : ℝ)
    (w : Fin e → ℂ) : levi (fun z => F z + a * G z + b) y w = levi F y w + a * levi G y w := by sorry

alias «LevelTowerAlt».«Comparison₂».«levi_shift» := P2M_LevelTowerAlt_Comparison__levi_shift_5fddcd41f0c6
