-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.fderiv_add_and_second_fderiv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:14.436135+00:00
-- url     : https://prove2.me/submissions/945a7900-0e6b-45fa-a8d6-dc5b4ebefe49

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_a1.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalPshRegularizationLogBoundStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalRegularizationGradientBoundStatement
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
import Definitions.hex_77.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalLeviPshRegularization
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {D : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {W : Set (Fin D → ℂ)} (hW : IsOpen W) {q p : (Fin D → ℂ) → ℝ}
    (hq : ContDiffOn ℝ ∞ q W) (hp : ContDiffOn ℝ ∞ p W) {z : Fin D → ℂ} (hz : z ∈ W) :
    fderiv ℝ (fun x => q x + p x) z = fderiv ℝ q z + fderiv ℝ p z ∧
    fderiv ℝ (fderiv ℝ (fun x => q x + p x)) z =
      fderiv ℝ (fderiv ℝ q) z + fderiv ℝ (fderiv ℝ p) z := by
  have hd : ∀ {f : (Fin D → ℂ) → ℝ}, ContDiffOn ℝ ∞ f W → ∀ x ∈ W, DifferentiableAt ℝ f x :=
    fun hf x hx => (hf.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
  have hd2 : ∀ f : (Fin D → ℂ) → ℝ, ContDiffOn ℝ ∞ f W →
      DifferentiableAt ℝ (fderiv ℝ f) z := fun f hf => by
    have h2 : ContDiffOn ℝ 2 f W := by exact_mod_cast contDiffOn_infty.1 hf 2
    exact ((h2.fderiv_of_isOpen (m := 1) hW one_add_one_eq_two.le).differentiableOn
      (by simp)).differentiableAt (hW.mem_nhds hz)
  have he : ∀ x ∈ W, fderiv ℝ (fun x => q x + p x) x = fderiv ℝ q x + fderiv ℝ p x :=
    fun x hx => fderiv_fun_add (hd hq x hx) (hd hp x hx)
  refine ⟨he z hz, ?_⟩
  have hev : fderiv ℝ (fun x => q x + p x) =ᶠ[𝓝 z] fun x => fderiv ℝ q x + fderiv ℝ p x :=
    Filter.eventually_of_mem (hW.mem_nhds hz) he
  rw [hev.fderiv_eq]
  exact fderiv_fun_add (hd2 q hq) (hd2 p hp)
end GlobalTheory.CompanionTheory.Ar.Giv
