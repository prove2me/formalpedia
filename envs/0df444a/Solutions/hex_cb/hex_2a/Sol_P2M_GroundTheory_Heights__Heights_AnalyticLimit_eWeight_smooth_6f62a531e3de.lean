-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_smooth_6f62a531e3de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:37.937655+00:00
-- url     : https://prove2.me/submissions/fbc4d953-a450-42f2-b357-64d03a3afef2

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_7c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartLeviThGe
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEWeight
import Theorems.hex_16.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_rSec_chart_6129b8f3e86f
import Theorems.hex_e6.hex_97.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_eWeight_eventually_const_73be987524a3
import Theorems.hex_cb.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isOpen_secOpen_5361407c75f5
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul levi_re_analytic levi_zero)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm tmax le_tmax tmax_le)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh logNormSec)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {A : FinHolAtlas D X} {L : LocPot X} {s : X → X → ℂ}
    (hL : IsPotential A L) (hs : IsSection A L s) {c₀ : ℝ} (hc₀ : 0 < c₀) (l : ℝ) :
    A.Smooth (eWeight L s c₀ l) := by
  obtain ⟨hcd, -⟩ := (regMax_thm (Fin 2)).1 1 one_pos
  intro k y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have ht : Tendsto (A.chart k).symm (𝓝 y) (𝓝 ((A.chart k).symm y)) :=
    (A.chart k).continuousAt_symm hy.1
  by_cases hq : (A.chart k).symm y ∈ secOpen s
  · have hev : eWeight L s c₀ l ∘ (A.chart k).symm =ᶠ[𝓝 y]
        fun y' => regMax 1 (fun j => eWeightPair L s c₀ l ((A.chart k).symm y') j) - 1 := by
      filter_upwards [ht.eventually ((isOpen_secOpen hL hs).mem_nhds hq)] with y' hy'
      have hy'' : (A.chart k).symm y' ∈ secOpen s := hy'
      simp only [Function.comp, eWeight, if_pos hy'']
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine (hcd.contDiffAt.comp y (contDiffAt_pi.2 fun j => ?_)).sub contDiffAt_const
    fin_cases j
    · show ContDiffAt ℝ ∞ (fun y' => -(c₀ * rSec L s ((A.chart k).symm y'))) y
      exact (contDiffAt_const.mul (rSec_chart hL hs k hy.1 hq).1).neg
    · exact contDiffAt_const
  · exact contDiffAt_const.congr_of_eventuallyEq
      (ht.eventually (eWeight_eventually_const hL hs hc₀ l hq))
end GroundTheory.Heights₂.Heights.AnalyticLimit
