-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_CxModel_exists_bound_log_ratio_32a8ceda29e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:58:30.844221+00:00
-- url     : https://prove2.me/submissions/cc63e39a-f7f8-4b77-b579-6a720555194e

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_8a.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsCompactImageClosureMid
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Theorems.hex_fe.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_holoOn_continuousAt_72410ad4715f
import Theorems.hex_10.hex_60.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isOpen_blockNonzero_764161bc1d35
import Theorems.hex_89.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_ratio_torusSmul_73e9d9b412a1
import Theorems.hex_8a.hex_06.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_log_ratio_4cded27f8e52
import Theorems.hex_b3.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Regular_continuous_of_atlasSmooth_9b3e9dc0f791
import Theorems.hex_7a.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Regular_regMax_bounds_7e37d99f8d7b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (Mollifier tmax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.Regular (BoundedPshData RegChartData PotentialCharts regMax_bounds
  continuous_of_atlasSmooth)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace CxModel
theorem _root_.solution {P : Ideal (MRing ι)} {d : ℕ} (M : CxModel P d) (A₁ A₂ : HermLine ι)
    (ha : A₁.a = A₂.a) (h₁ : IsSmoothHerm A₁) (h₂ : IsSmoothHerm A₂) :
    ∃ C : ℝ, ∀ z ∈ mcPts P, |Real.log (A₁.h z) - Real.log (A₂.h z)| ≤ C := by
  set L : ((Σ k, ι k) → ℂ) → ℝ := fun z => Real.log (A₁.h z) - Real.log (A₂.h z) with hLdef
  have hL := continuousOn_log_ratio A₁ A₂ h₁ h₂
  have key : ∀ x : M.Xc, ∃ b : ℝ, ∃ V ∈ 𝓝 x, ∀ z ∈ mcPts P, M.proj z ∈ V → |L z| ≤ b := by
    intro x
    obtain ⟨U, hUo, hxU, s, hs, hhol⟩ := M.sections x
    have hsc : ContinuousAt s x := continuousAt_pi.2 fun p => holoOn_continuousAt (hhol p) hxU
    have hsx := (hs x hxU).1
    have hLs : ContinuousAt (fun y => L (s y)) x :=
      (hL.continuousAt (isOpen_blockNonzero.mem_nhds hsx.1)).comp hsc
    have hev : ∀ᶠ y in 𝓝 x, |L (s y) - L (s x)| < 1 := by
      have := hLs.eventually (Metric.ball_mem_nhds (L (s x)) one_pos)
      filter_upwards [this] with y hy
      rw [Real.dist_eq] at hy
      exact hy
    refine ⟨|L (s x)| + 1, {y | y ∈ U ∧ |L (s y) - L (s x)| < 1}, inter_mem (hUo.mem_nhds hxU) hev,
      fun z hz hzV => ?_⟩
    obtain ⟨hyU, hlt⟩ := hzV
    obtain ⟨hsm, hsp⟩ := hs (M.proj z) hyU
    obtain ⟨c, hc, hzc⟩ := (M.fibre _ hsm z hz).1 hsp
    have hLz : L z = L (s (M.proj z)) :=
      calc L z = L (torusSmul c (s (M.proj z))) := congrArg L hzc
        _ = L (s (M.proj z)) := log_ratio_torusSmul A₁ A₂ ha c hc hsm.1
    rw [hLz]
    have := abs_sub_abs_le_abs_sub (L (s (M.proj z))) (L (s x))
    linarith
  choose b V hV hb using key
  obtain ⟨t, -, hcov⟩ := (isCompact_univ : IsCompact (univ : Set M.Xc)).elim_nhds_subcover V
    (fun x _ => hV x)
  refine ⟨∑ x ∈ t, |b x|, fun z hz => ?_⟩
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.1 (hcov (mem_univ (M.proj z)))
  calc |L z| ≤ b x := hb x z hz hzx
    _ ≤ |b x| := le_abs_self _
    _ ≤ ∑ x ∈ t, |b x| := Finset.single_le_sum (fun i _ => abs_nonneg (b i)) hxt
end CxModel
end GroundTheory.Heights₂.Heights.LowerBoundFree
