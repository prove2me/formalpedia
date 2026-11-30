-- Prove2me | solution 1 for LevelTowerAlt.Bdd.local_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:27.673628+00:00
-- url     : https://prove2.me/submissions/c9d7c967-89c2-47f5-97c5-c723f78a5940

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Theorems.hex_a9.hex_b8.Thm_LevelTowerAlt_Bdd_isPsh_comp
import Theorems.hex_5c.hex_16.Thm_LevelTowerAlt_Bdd_PH_add
import Theorems.hex_02.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_isPsh_add_re_add_const_0a5634d4ff25
import Theorems.hex_3d.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_congr_05465f95f447


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd
namespace LevelTowerAlt.Bdd
theorem _root_.solution {m n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℝ} (hc : ContinuousOn φ U)
    (hφ : IsPsh U φ) {F : (Fin m → ℂ) → Fin n → ℂ} {v : Fin m → ℂ} (hF : AnalyticAt ℂ F v) (hv : F v ∈ U)
    {f g : (Fin m → ℂ) → ℝ} (hf : PH f v) (hg : ∀ᶠ u in 𝓝 v, g u = φ (F u) + f u) :
    ContinuousAt g v ∧ ∃ V, IsOpen V ∧ v ∈ V ∧ IsPsh V g := by
  obtain ⟨G, hG, hfG⟩ := hf
  have he : ∀ᶠ u in 𝓝 v, g u = φ (F u) + (G u).re + 0 := by
    filter_upwards [hg, hfG] with u a b
    rw [a, b, add_zero]
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousAt (fun u => φ (F u) + (G u).re + 0) v :=
      (((hc.continuousAt (hU.mem_nhds hv)).comp hF.continuousAt).add
        (Complex.continuous_re.continuousAt.comp hG.continuousAt)).add continuousAt_const
    exact h1.congr (he.mono fun u h => h.symm)
  · obtain ⟨V, hV, hVo, hvV⟩ := _root_.eventually_nhds_iff.1 ((he.and hF.eventually_analyticAt).and
      (hG.eventually_analyticAt.and (hF.continuousAt.eventually (hU.mem_nhds hv))))
    refine ⟨V, hVo, hvV, GroundTheory.Heights₂.Heights.Regular.isPsh_congr (fun u hu => (hV u hu).1.1.symm) ?_⟩
    exact GroundTheory.Heights₂.Heights.NineStatements.isPsh_add_re_add_const hVo
      (isPsh_comp hU hVo hc hφ (fun u hu => (hV u hu).1.2) fun u hu => (hV u hu).2.2)
      (fun u hu => (hV u hu).2.1.differentiableAt.differentiableWithinAt) 0
end LevelTowerAlt.Bdd
