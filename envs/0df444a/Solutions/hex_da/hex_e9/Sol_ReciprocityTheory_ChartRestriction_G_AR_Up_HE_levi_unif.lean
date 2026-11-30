-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.levi_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:17.965783+00:00
-- url     : https://prove2.me/submissions/31052958-48c7-458b-983c-3104e4dbcbbe

import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Definitions.hex_4f.hex_a9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ImportsAlt
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wdb_contDiffOn
import Theorems.hex_a3.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_wd_continuousOn
import Theorems.hex_6d.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_leviV_scale
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) {g : V n → ℝ} (hg : ContDiffOn ℝ ∞ g U) {K : Set (V n)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hpos : ∀ z ∈ K, ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < (leviV n (fun w => (g w : ℂ)) z ξ).re) :
    ∃ c > 0, ∀ z ∈ K, ∀ ξ : Fin n → ℂ,
      c * ∑ j, ‖ξ j‖ ^ 2 ≤ (leviV n (fun w => (g w : ℂ)) z ξ).re := by
  have hG : ContDiffOn ℝ ∞ (fun w => (g w : ℂ)) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hg).congr (fun x _ => by simp)
  have hcont : ContinuousOn
      (fun p : V n × (Fin n → ℂ) => (leviV n (fun w => (g w : ℂ)) p.1 p.2).re)
      (K ×ˢ sphere (0 : Fin n → ℂ) 1) := by
    refine Complex.continuous_re.comp_continuousOn
      (f := fun p : V n × (Fin n → ℂ) => leviV n (fun w => (g w : ℂ)) p.1 p.2) ?_
    show ContinuousOn (fun p : V n × (Fin n → ℂ) => ∑ j, ∑ k,
      wd n j (wdb n k (fun w => (g w : ℂ))) p.1 * p.2 j * (starRingEnd ℂ) (p.2 k)) _
    refine continuousOn_finset_sum _ fun j _ => continuousOn_finset_sum _ fun k _ => ?_
    have hw : ContinuousOn
        (fun p : V n × (Fin n → ℂ) => wd n j (wdb n k (fun w => (g w : ℂ))) p.1)
        (K ×ˢ sphere (0 : Fin n → ℂ) 1) :=
      (wd_continuousOn hU (wdb_contDiffOn hU hG k) j).comp continuousOn_fst
        (fun p hp => hKU hp.1)
    refine (hw.mul ?_).mul ?_
    · exact ((continuous_apply j).comp continuous_snd).continuousOn
    · exact (Complex.continuous_conj.comp ((continuous_apply k).comp continuous_snd)).continuousOn
  by_cases hne : (K ×ˢ sphere (0 : Fin n → ℂ) 1).Nonempty
  · obtain ⟨p0, hp0, hmin⟩ :=
      (hK.prod (isCompact_sphere (0 : Fin n → ℂ) 1)).exists_isMinOn hne hcont
    have hp0ne : p0.2 ≠ 0 := by
      intro h
      have h1 := hp0.2
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact zero_ne_one h1
    have hc0 : 0 < (leviV n (fun w => (g w : ℂ)) p0.1 p0.2).re := hpos p0.1 hp0.1 p0.2 hp0ne
    refine ⟨(leviV n (fun w => (g w : ℂ)) p0.1 p0.2).re / ((n : ℝ) + 1),
      div_pos hc0 (by positivity), ?_⟩
    intro z hz ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [leviV]
    · have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hη : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : Fin n → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
      have hm : (leviV n (fun w => (g w : ℂ)) p0.1 p0.2).re
          ≤ (leviV n (fun w => (g w : ℂ)) z (‖ξ‖⁻¹ • ξ)).re :=
        isMinOn_iff.1 hmin (z, ‖ξ‖⁻¹ • ξ) (Set.mk_mem_prod hz hη)
      have hξη : (fun j => ((‖ξ‖ : ℝ) : ℂ) * (‖ξ‖⁻¹ • ξ) j) = ξ := by
        funext j
        rw [Pi.smul_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
      have key : (leviV n (fun w => (g w : ℂ)) z ξ).re
          = ‖ξ‖ ^ 2 * (leviV n (fun w => (g w : ℂ)) z (‖ξ‖⁻¹ • ξ)).re :=
        (congrArg (fun v => (leviV n (fun w => (g w : ℂ)) z v).re) hξη.symm).trans
          (leviV_scale (fun w => (g w : ℂ)) z ‖ξ‖ (‖ξ‖⁻¹ • ξ))
      have hsum : ∑ j, ‖ξ j‖ ^ 2 ≤ ((n : ℝ) + 1) * ‖ξ‖ ^ 2 := by
        calc ∑ j, ‖ξ j‖ ^ 2 ≤ ∑ _j : Fin n, ‖ξ‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => by gcongr; exact norm_le_pi_norm ξ j
          _ = (n : ℝ) * ‖ξ‖ ^ 2 := by simp
          _ ≤ ((n : ℝ) + 1) * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
      rw [key]
      calc (leviV n (fun w => (g w : ℂ)) p0.1 p0.2).re / ((n : ℝ) + 1) * ∑ j, ‖ξ j‖ ^ 2
          ≤ (leviV n (fun w => (g w : ℂ)) p0.1 p0.2).re / ((n : ℝ) + 1)
              * (((n : ℝ) + 1) * ‖ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (div_pos hc0 (by positivity)).le
        _ = (leviV n (fun w => (g w : ℂ)) p0.1 p0.2).re * ‖ξ‖ ^ 2 := by
            rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
        _ ≤ ‖ξ‖ ^ 2 * (leviV n (fun w => (g w : ℂ)) z (‖ξ‖⁻¹ • ξ)).re := by
            nlinarith [hm, sq_nonneg ‖ξ‖]
  · refine ⟨1, one_pos, ?_⟩
    intro z hz ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [leviV]
    · exfalso
      apply hne
      refine ⟨(z, ‖ξ‖⁻¹ • ξ), hz, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos_iff.2 hξ).ne']
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
