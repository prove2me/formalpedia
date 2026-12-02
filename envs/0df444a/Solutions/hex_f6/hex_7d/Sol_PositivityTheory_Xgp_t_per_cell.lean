-- Prove2me | solution 1 for PositivityTheory.Xgp.t_per_cell
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:04.3968+00:00
-- url     : https://prove2.me/submissions/75af5bde-6a7c-44f4-937c-4088d61a8966

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_82.hex_0d.Thm_PositivityTheory_Xgp_per_cell_low_tri
import Theorems.hex_af.hex_36.Thm_ReciprocityTheory_AnForm_P_cellMat_zero
import Theorems.hex_b5.hex_24.Thm_PositivityTheory_Xgp_per_cell_up_of_tri
import Theorems.hex_9a.hex_6e.Thm_PositivityTheory_Xgp_per_cell_inv_an
import Theorems.hex_e0.hex_fb.Thm_PositivityTheory_Xgp_per_cell_an_FF
import Theorems.hex_31.hex_9e.Thm_PositivityTheory_Xgp_per_cell_der_FF
import Theorems.hex_fe.hex_56.Thm_PositivityTheory_Xgp_per_cell_inj_LL
import Theorems.hex_90.hex_be.Thm_PositivityTheory_Xgp_per_cell_key
import Theorems.hex_e4.hex_29.Thm_PositivityTheory_Xgp_per_cell_LL_apply
import Theorems.hex_4c.hex_af.Thm_PositivityTheory_Xgp_per_cell_up_tri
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
open Filter Topology Matrix ReciprocityTheory.AnForm.P
open PositivityTheory.Xgp.per_cell

set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

theorem solution : ∀ (e N : ℕ)
    (g : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ) (x₀ : Fin e → ℂ),
    (∀ a b, AnalyticAt ℂ (fun x => g x a b) x₀) →
    (g x₀).BlockTriangular id → IsUnit (g x₀).det →
    ∃ (z : (Fin e → ℂ) → Pairs N → ℂ)
      (b : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ),
      AnalyticAt ℂ z x₀ ∧ (∀ p q, AnalyticAt ℂ (fun x => b x p q) x₀) ∧
      z x₀ = 0 ∧
      (∀ᶠ x in 𝓝 x₀, (b x).BlockTriangular id ∧ IsUnit (b x).det ∧
        g x = cellMat N (z x) * b x) ∧
      ∀ v, fderiv ℂ z x₀ v = 0 ↔
        ((g x₀)⁻¹ * Matrix.of fun p q => fderiv ℂ (fun x => g x p q) x₀ v).BlockTriangular id := by
  intro e N g x₀ han hb hd
  classical
  have hFa : FF (g x₀) = g x₀ := by
    unfold FF
    rw [low_tri hb, ReciprocityTheory.AnForm.P.cellMat_zero N, up_of_tri hb,
      Matrix.one_mul]
    rfl
  obtain ⟨ψ, hψan, hψ0, hψeq, hψder⟩ :=
    inv_an FF (g x₀) (LL (g x₀)) (an_FF (g x₀)) (der_FF hb) (inj_LL hb hd)
  rw [hFa] at hψan hψ0 hψeq hψder
  have hg : AnalyticAt ℂ (fun x p q => g x p q) x₀ :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.2 fun q => han p q
  let φ : (Fin e → ℂ) → Fin N → Fin N → ℂ := fun x => ψ (g x)
  let z : (Fin e → ℂ) → Pairs N → ℂ := fun x => low (φ x)
  let b : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun x => Matrix.of (up (φ x))
  have hφ : AnalyticAt ℂ φ x₀ := hψan.comp hg
  have hz : AnalyticAt ℂ z x₀ := (low.analyticAt (φ x₀)).comp hφ
  have hup : AnalyticAt ℂ (fun x => up (φ x)) x₀ := (up.analyticAt (φ x₀)).comp hφ
  refine ⟨z, b, hz, ?_, ?_, ?_, ?_⟩
  · intro p q
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hup p) q
  · change low (ψ (g x₀)) = 0
    rw [hψ0]
    exact low_tri hb
  · have hb0 : b x₀ = g x₀ := by
      change Matrix.of (up (ψ (g x₀))) = g x₀
      rw [hψ0, up_of_tri hb]
      rfl
    have hbc : ContinuousAt b x₀ := hup.continuousAt
    have hdc : ContinuousAt (fun x => (b x).det) x₀ :=
      continuous_id.matrix_det.continuousAt.comp hbc
    have hd0 : (b x₀).det ≠ 0 := by
      rw [hb0]
      exact isUnit_iff_ne_zero.mp hd
    have hde := hdc.eventually_ne hd0
    have hge := hg.continuousAt.tendsto.eventually hψeq
    filter_upwards [hde, hge] with x hdet hprod
    refine ⟨up_tri (φ x), isUnit_iff_ne_zero.mpr hdet, ?_⟩
    change g x = FF (ψ (g x))
    exact hprod.symm
  · intro v
    let DG : (Fin e → ℂ) →L[ℂ] (Fin N → Fin N → ℂ) :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.pi fun q =>
        fderiv ℂ (fun x => g x p q) x₀
    have hgD : HasFDerivAt (fun x p q => g x p q) DG x₀ := by
      apply hasFDerivAt_pi.2
      intro p
      apply hasFDerivAt_pi.2
      intro q
      exact (han p q).differentiableAt.hasFDerivAt
    have hzD : HasFDerivAt z
        (low.comp ((fderiv ℂ ψ (g x₀)).comp DG)) x₀ :=
      low.hasFDerivAt.comp x₀ (hψan.differentiableAt.hasFDerivAt.comp x₀ hgD)
    have hdz : fderiv ℂ z x₀ v = low (fderiv ℂ ψ (g x₀) (DG v)) := by
      rw [hzD.fderiv]
      rfl
    rw [hdz]
    have hk := key (g x₀) (Matrix.of (up (fderiv ℂ ψ (g x₀) (DG v)))) hb hd
      (up_tri (fderiv ℂ ψ (g x₀) (DG v))) (low (fderiv ℂ ψ (g x₀) (DG v)))
    rw [← LL_apply, hψder] at hk
    exact hk

#print axioms solution
