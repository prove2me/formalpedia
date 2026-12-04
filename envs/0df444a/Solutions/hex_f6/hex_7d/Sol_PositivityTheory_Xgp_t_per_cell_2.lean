-- Prove2me | solution 2 for PositivityTheory.Xgp.t_per_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:59:36.761608+00:00
-- url     : https://prove2.me/submissions/c3a0afcb-5473-4bb5-bc7f-8a6fe969a1f2

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_9a.hex_6e.Thm_PositivityTheory_Xgp_per_cell_inv_an
import Theorems.hex_4c.hex_af.Thm_PositivityTheory_Xgp_per_cell_up_tri
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Xgp_per_cell_key
import Theorems.hex_e4.hex_29.Thm_PositivityTheory_Xgp_per_cell_LL_apply
import Theorems.hex_e0.hex_fb.Thm_PositivityTheory_Xgp_per_cell_an_FF
import Theorems.hex_82.hex_0d.Thm_PositivityTheory_Xgp_per_cell_low_tri
import Theorems.hex_b5.hex_24.Thm_PositivityTheory_Xgp_per_cell_up_of_tri
import Theorems.hex_31.hex_9e.Thm_PositivityTheory_Xgp_per_cell_der_FF
import Theorems.hex_fe.hex_56.Thm_PositivityTheory_Xgp_per_cell_inj_LL
import Theorems.hex_af.hex_36.Thm_ReciprocityTheory_AnForm_P_cellMat_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory.Xgp.per_cell
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (e N : ℕ) (g : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ) (x₀ : Fin e → ℂ), (∀ a b, AnalyticAt ℂ (fun x => g x a b) x₀) → (g x₀).BlockTriangular id → IsUnit (g x₀).det → ∃ (z : (Fin e → ℂ) → Pairs N → ℂ) (b : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ), AnalyticAt ℂ z x₀ ∧ (∀ p q, AnalyticAt ℂ (fun x => b x p q) x₀) ∧ z x₀ = 0 ∧ (∀ᶠ x in 𝓝 x₀, (b x).BlockTriangular id ∧ IsUnit (b x).det ∧ g x = cellMat N (z x) * b x) ∧ ∀ v, fderiv ℂ z x₀ v = 0 ↔ ((g x₀)⁻¹ * Matrix.of fun p q => fderiv ℂ (fun x => g x p q) x₀ v).BlockTriangular id := by
  intro e N g x₀ hg hb hd
  obtain ⟨ψ, hψ, hψ0, hev, hder⟩ := inv_an FF _ _ (an_FF _) (der_FF hb) (inj_LL hb hd)
  have hF0 : FF (fun a b => g x₀ a b) = fun a b => g x₀ a b := by
    funext a b
    rw [FF, low_tri hb, up_of_tri hb, cellMat_zero N, Matrix.one_mul]
    rfl
  rw [hF0] at hψ hψ0 hev hder
  let G : (Fin e → ℂ) → Fin N → Fin N → ℂ := fun x a b => g x a b
  have hG : AnalyticAt ℂ G x₀ := analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => hg a b
  have hM : AnalyticAt ℂ (ψ ∘ G) x₀ := AnalyticAt.comp (f := G) hψ hG
  have hB : ∀ p q, AnalyticAt ℂ (fun x => up (ψ (G x)) p q) x₀ := fun p q =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((up.analyticAt _).comp hM) p) q
  refine ⟨fun x => low (ψ (G x)), fun x => Matrix.of (up (ψ (G x))), (low.analyticAt _).comp hM, hB, ?_, ?_,
    fun v => ?_⟩
  · show low (ψ fun a b => g x₀ a b) = 0
    rw [hψ0, low_tri hb]
  · have hc : ContinuousAt (fun x => (Matrix.of (up (ψ (G x)))).det) x₀ :=
      (continuous_id.matrix_det).continuousAt.comp
        (continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => (hB p q).continuousAt)
    have h0 : (Matrix.of (up (ψ (G x₀)))).det ≠ 0 := by
      show (Matrix.of (up (ψ fun a b => g x₀ a b))).det ≠ 0
      rw [hψ0, up_of_tri hb]
      exact hd.ne_zero
    filter_upwards [hc.eventually_ne h0, hG.continuousAt.eventually hev] with x h1 h2
    refine ⟨up_tri _, h1.isUnit, ?_⟩
    ext a b
    exact (congrFun (congrFun h2 a) b).symm
  · have h1 : HasFDerivAt (fun x => low (ψ (G x))) (low.comp ((fderiv ℂ ψ (G x₀)).comp (fderiv ℂ G x₀))) x₀ :=
      low.hasFDerivAt.comp _ (HasFDerivAt.comp (f := G) _ hψ.differentiableAt.hasFDerivAt
        hG.differentiableAt.hasFDerivAt)
    have h2 : (Matrix.of fun p q => fderiv ℂ (fun x => g x p q) x₀ v) = Matrix.of (fderiv ℂ G x₀ v) := by
      ext p q
      have h3 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hG.differentiableAt.hasFDerivAt p) q
      rw [Matrix.of_apply, Matrix.of_apply, h3.fderiv]
      rfl
    rw [h1.fderiv, h2, ← hder (fderiv ℂ G x₀ v), LL_apply]
    exact key _ _ hb hd (up_tri _) _
end PositivityTheory.Xgp
