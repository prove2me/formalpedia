-- Prove2me | Theorems.hex_1d.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_thGe_pullback_8f8f663f6bbe
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_thGe_pullback_8f8f663f6bbe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:05.543239+00:00
-- url     : https://prove2.me/theorems/1dd5ae6d-5201-503e-a2c8-502f28429a97
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit th Ge pullback 8f8f663f6bbe: P2 M Ground Theory Heights  Heights Analytic Limit th Ge pullback 8f8f663f6bbe
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit th Ge pullback 8f8f663f6bbe construction uses the P2 M Ground Theory Heights  Heights Analytic Limit th Ge pullback 8f8f663f6bbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Pullback.lean#L66-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Pullback.lean#L66-L132

import Mathlib
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_e6.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Pullback
import Theorems.hex_cf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_compat_chart_63c19b4cc322
import Theorems.hex_6e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_contDiffAt_comp_symm_0d25af8a761a
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential HoloMap IsDegreeOff mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ThGe ell errE)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe (compat_chart contDiffAt_comp_symm)
noncomputable section
variable {D E : ℕ} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  {B : FinHolAtlas D Y} {A : FinHolAtlas E Z} {f : Y → Z}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_thGe_pullback_8f8f663f6bbe {R' : RegChartData B} {R : RegChartData A} (hP : IsPullbackData R' R f)
    {K : ℝ} (hK : ∀ (x x' : Y) (k : Fin B.n),
      ∀ y ∈ (B.chart k).target ∩ (B.chart k).symm ⁻¹' (R'.om.U x ∩ f ⁻¹' R.om.U (f x')),
      ∀ w : Fin D → ℂ, levi ((fun z => R.om.φ (f x') (f z)) ∘ (B.chart k).symm) y w ≤
        K * levi (R'.om.φ x ∘ (B.chart k).symm) y w)
    {g : Z → ℝ} (hg : A.Smooth g) {e e' : ℝ} (hS : ThGe A R.θ g R.om (-e))
    (he : |e| * |K| ≤ e') : ThGe B R'.θ (g ∘ f) R'.om (-e') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«thGe_pullback» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_thGe_pullback_8f8f663f6bbe
