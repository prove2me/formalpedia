-- Prove2me | solution 1 for LevelTowerAlt.conj_of_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:04:53.344452+00:00
-- url     : https://prove2.me/submissions/8f362cea-d672-46e4-bec8-1d257e0d1ae2

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_72.hex_0a.Thm_P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace LevelTowerAlt
theorem _root_.solution {h : (𝓞 E →+* ℂ) → ℂ} (hr : ∀ a, (∑ s : 𝓞 E →+* ℂ, s a * h s).im = 0)
    (s : 𝓞 E →+* ℂ) : h ((starRingEnd ℂ).comp s) = conj (h s) := by
  have key : ∀ t, h t = conj (h ((starRingEnd ℂ).comp t)) := by
    refine emb_uniq₂ (W := ℂ) (fun a => ?_)
    have hc : conj (∑ t : 𝓞 E →+* ℂ, t a * h t) = ∑ t : 𝓞 E →+* ℂ, t a * h t :=
      Complex.conj_eq_iff_im.mpr (hr a)
    simp only [smul_eq_mul]
    rw [← hc, map_sum]
    simp only [map_mul]
    exact Fintype.sum_equiv (cjEquiv E) _ _ (fun t => by simp [cjEquiv, cj_cj])
  rw [key ((starRingEnd ℂ).comp s), cj_cj]
end LevelTowerAlt
