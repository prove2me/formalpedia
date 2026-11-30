-- Prove2me | solution 1 for LevelTowerAlt.ip_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:22.464894+00:00
-- url     : https://prove2.me/submissions/6124afb3-ff51-4d6b-8cfa-8b72755ab95c

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_df.hex_9f.Thm_LevelTowerAlt_imB_apply
import Theorems.hex_6a.hex_66.Thm_LevelTowerAlt_imB_P
import Theorems.hex_d6.hex_a4.Thm_LevelTowerAlt_span_top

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution (a : 𝓞 E) (x y : Fin g → ℂ) :
    R.ip y (R.B a x) = R.ip (R.B (IsCMField.ringOfIntegersComplexConj E a) y) x := by
  set a' := IsCMField.ringOfIntegersComplexConj E a with ha'
  have hadj : ∀ u v : Λ, R.form (a • v) u = R.form v (a' • u) := fun u v => R.adj a a' rfl v u
  have hlat : ∀ u v : Λ, (R.ip (R.P u) (R.B a (R.P v))).im = (R.ip (R.B a' (R.P u)) (R.P v)).im := by
    intro u v
    rw [← R.act, ← R.act, ← imB_apply, ← imB_apply, imB_P, imB_P, hadj]
  have hIm : ∀ u v : Fin g → ℂ, (R.ip u (R.B a v)).im = (R.ip (R.B a' u) v).im := by
    let F := (imB R).compl₂ ((R.B a).restrictScalars ℝ)
    let G := (imB R).comp ((R.B a').restrictScalars ℝ)
    have hFG : F = G := by
      refine LinearMap.ext_on_range (span_top R) fun u => ?_
      refine LinearMap.ext_on_range (span_top R) fun v => ?_
      simp only [F, G, LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, imB_apply]
      exact hlat u v
    intro u v
    have h0 := congrArg (fun f => f u v) hFG
    simpa [F, G, imB_apply] using h0
  apply Complex.ext
  · have h1 := hIm y (Complex.I • x)
    rw [map_smul, ip_smul_right, ip_smul_right] at h1
    simpa using h1
  · exact hIm y x
end LevelTowerAlt
