-- Prove2me | solution 1 for GlobalTheory.CoordDivision.hadamard_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:37.575465+00:00
-- url     : https://prove2.me/submissions/fe6cfe6d-831e-44b9-9a1d-7355abe0e001

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
import Theorems.hex_b9.hex_0e.Thm_GlobalTheory_CoordDivision_seg_mem_ball
import Theorems.hex_88.hex_76.Thm_GlobalTheory_CoordDivision_seg_one
import Theorems.hex_cc.hex_01.Thm_GlobalTheory_CoordDivision_seg_zero_apply
import Theorems.hex_ec.hex_3a.Thm_GlobalTheory_CoordDivision_seg_of_eq_zero
import Theorems.hex_2b.hex_fb.Thm_GlobalTheory_differentiableOn_intervalIntegral_of_holomorphic_of_continuousOn
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
open GlobalTheory GlobalTheory.CoordDivision
namespace GlobalTheory.CoordDivision
theorem _root_.solution {e : ℕ} (h : (Fin e → ℂ) → ℂ) (z0 : Fin e → ℂ) (r : ℝ) (k : Fin e) :
    0 < r → z0 k = 0 → AnalyticOnNhd ℂ h (Metric.ball z0 r) →
    (∀ z ∈ Metric.ball z0 r, z k = 0 → h z = 0) →
    ∃ g : (Fin e → ℂ) → ℂ, ContDiffOn ℝ ∞ g (Metric.ball z0 r) ∧
      g z0 = fderiv ℂ h z0 (Pi.single k 1) ∧ ∀ z ∈ Metric.ball z0 r, h z = z k * g z := by
  intro hr hz0 hh hzero
  set U := ball z0 r with hU_def
  have hU : IsOpen U := isOpen_ball
  set φ : (Fin e → ℂ) → ℂ := fun w => fderiv ℂ h w (Pi.single k 1) with hφ_def
  have hφa : AnalyticOnNhd ℂ φ U := by
    intro w hw
    have hA : AnalyticAt ℂ (fderiv ℂ h) w := hh.fderiv w hw
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1 : Fin e → ℂ)).analyticAt _).comp hA
  have hφc : ContinuousOn φ U := hφa.continuousOn
  have hφd : DifferentiableOn ℂ φ U := hφa.differentiableOn
  have hsegc : Continuous (Function.uncurry (seg k)) := by
    unfold Function.uncurry seg; fun_prop
  have hsegd : ∀ t : ℝ, Differentiable ℂ (seg k t) := by
    intro t; unfold seg; fun_prop
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ U, seg k t z ∈ U := fun t ht z hz =>
    seg_mem_ball hr hz0 ht hz
  have huIcc : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le zero_le_one
  have hI := differentiableOn_intervalIntegral_of_holomorphic_of_continuousOn
    (F := fun t z => φ (seg k t z)) hU (a := 0) (b := 1)
    (by
      refine hφc.comp hsegc.continuousOn ?_
      rintro ⟨t, z⟩ ⟨ht, hz⟩
      exact hmaps t (huIcc ▸ ht) z hz)
    (fun t ht => hφd.comp (hsegd t).differentiableOn fun z hz => hmaps t (huIcc ▸ ht) z hz)
  set g : (Fin e → ℂ) → ℂ := fun z => ∫ t in (0 : ℝ)..1, φ (seg k t z) with hg_def
  refine ⟨g, ?_, ?_, ?_⟩
  · have ha : AnalyticOnNhd ℂ g U := ReciprocityTheory.AnForm.Osgood.osgood e U g hU hI.1
    exact (ha.contDiffOn (n := ∞) hU.uniqueDiffOn).restrict_scalars ℝ
  · simp only [hg_def, seg_of_eq_zero k _ hz0]
    simp [hφ_def]
  · intro z hz
    have hderiv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ => h (seg k s z))
        (z k * φ (seg k t z)) t := by
      intro t ht
      have hw : seg k t z ∈ U := hmaps t (huIcc ▸ ht) z hz
      have hf : HasFDerivAt h (fderiv ℂ h (seg k t z)) (seg k t z) :=
        ((hh _ hw).differentiableAt).hasFDerivAt
      have hγ : HasDerivAt (fun s : ℝ => seg k s z) (z k • (Pi.single k 1 : Fin e → ℂ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => (((s : ℂ) - 1) * z k)) (z k) t := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (1 : ℂ)).mul_const (z k)
          simpa using this
        have h2 := (h1.smul_const (Pi.single k 1 : Fin e → ℂ)).const_add z
        simpa [seg] using h2
      have := (hf.restrictScalars ℝ).comp_hasDerivAt t hγ
      have e1 : fderiv ℂ h (seg k t z) (z k • (Pi.single k 1 : Fin e → ℂ)) = z k * φ (seg k t z) := by
        simp [hφ_def, map_smul]
      rw [← e1]
      exact this
    have hcont : ContinuousOn (fun t => z k * φ (seg k t z)) [[(0 : ℝ), 1]] := by
      refine continuousOn_const.mul (hφc.comp (hsegc.comp (Continuous.prodMk_left z)).continuousOn ?_)
      intro t ht
      exact hmaps t (huIcc ▸ ht) z hz
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)
    rw [intervalIntegral.integral_const_mul, seg_one,
      hzero _ (hmaps 0 ⟨le_rfl, zero_le_one⟩ z hz) (seg_zero_apply k z), sub_zero] at hftc
    exact hftc.symm
end GlobalTheory.CoordDivision
