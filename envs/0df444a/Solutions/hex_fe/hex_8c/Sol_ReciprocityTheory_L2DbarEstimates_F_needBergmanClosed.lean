-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.needBergmanClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:47.998679+00:00
-- url     : https://prove2.me/submissions/b8639278-e1e4-4acf-9d8d-bc78bf1664fe

import Definitions.hex_e5.hex_15.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedCoreOfRegM
import Definitions.hex_d9.hex_43.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedEval
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Closed
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_66.hex_e8.Thm_ReciprocityTheory_L2DbarEstimates_F_closedCore_of_regM
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
private lemma lintegral_enorm_sq_wvol_eq_wint (n : ℕ) {M : Type*} [MeasurableSpace M] (z : M → V n) (ψ : M → ℝ)
    (hψ : Measurable ψ) (u : M → ℂ) :
    ∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂(H.wvol n z ψ) = wint n z u ψ := by
  have hdm : Measurable fun x => ENNReal.ofReal (Real.exp (-ψ x)) :=
    (Real.measurable_exp.comp hψ.neg).ennreal_ofReal
  rw [H.wvol, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hdm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold wint
  refine lintegral_congr fun x => ?_
  have h2 : ‖u x‖ₑ ^ (2:ℝ) = ENNReal.ofReal (‖u x‖ ^ 2) := by
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_num
  simp only [Pi.mul_apply]
  rw [h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
end
end ReciprocityTheory.L2DbarEstimates.F
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (hReg : RegMStatement n M) :
    H.NeedBergmanClosed n M := by
  intro z hz ψ hψ
  have hdm : Measurable fun x => ENNReal.ofReal (Real.exp (-ψ x)) :=
    (Real.measurable_exp.comp hψ.measurable.neg).ennreal_ofReal
  have hac : vol n z ≪ H.wvol n z ψ :=
    withDensity_absolutelyContinuous' hdm.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hac' : H.wvol n z ψ ≪ vol n z := withDensity_absolutelyContinuous _ _
  refine IsSeqClosed.isClosed ?_
  intro Fs F hFs hlim
  have hex : ∀ k, ∃ f : M → ℂ, Holo n z f ∧ (Fs k : M → ℂ) =ᵐ[H.wvol n z ψ] f := hFs
  choose fk hfk hFk using hex
  have hF : AEStronglyMeasurable (⇑F) (vol n z) := (Lp.aestronglyMeasurable F).mono_ac hac
  have key : ∀ k, eLpNorm (⇑(Fs k) - ⇑F) 2 (H.wvol n z ψ) =
      wint n z (fun x => fk k x - F x) ψ ^ (1 / (2:ℝ)) := by
    intro k
    rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    rw [lintegral_congr_ae (g := fun x => ‖fk k x - F x‖ₑ ^ (2:ℝ))
      ((hFk k).mono fun x hx => by simp only [Pi.sub_apply, hx])]
    exact lintegral_enorm_sq_wvol_eq_wint n z ψ hψ.measurable _
  have hT : Tendsto (fun k => wint n z (fun x => fk k x - F x) ψ) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim
    have h2 := ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto 0).comp h1
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [key k, ← ENNReal.rpow_mul]
    norm_num
  obtain ⟨G, hG, hFG⟩ := closedCore_of_regM n M hReg z hz ψ hψ fk (⇑F) hfk hF hT
  exact ⟨G, hG, hac'.ae_le hFG⟩
end ReciprocityTheory.L2DbarEstimates.F
