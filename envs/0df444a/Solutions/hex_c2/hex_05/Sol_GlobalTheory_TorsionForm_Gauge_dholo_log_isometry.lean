-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.dholo_log_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:34.650882+00:00
-- url     : https://prove2.me/submissions/f1649dad-c93e-4fb7-9c47-d7db6f98cebe

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
import Theorems.hex_fc.hex_11.Thm_GlobalTheory_TorsionForm_Gauge_fderiv_real_I_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {B : Set E} {h h' : Pt E g → ℝ} {φ : Pt E g → ℂ} {P : Pt E g}
    (hB : IsOpen B) (hP : P ∈ cov B g) (hφ : DifferentiableAt ℂ φ P)
    (hφ0 : ∀ Q ∈ cov B g, φ Q ≠ 0) (hh0 : ∀ Q ∈ cov B g, 0 < h Q) (hh : DifferentiableAt ℝ h P)
    (hiso : IsIsometry B h h' φ) (v : Pt E g) :
    d10 (fun Q => (Real.log (h' Q) : ℂ)) P v =
      d10 (fun Q => (Real.log (h Q) : ℂ)) P v - fderiv ℝ φ P v / φ P := by
  have hO : IsOpen (cov B g) := hB.prod isOpen_univ
  have hN : cov B g ∈ 𝓝 P := hO.mem_nhds hP
  have hφR : DifferentiableAt ℝ φ P := hφ.restrictScalars ℝ
  set ψ : Pt E g → ℂ := fun Q => φ Q * star (φ Q) with hψ
  set D := fderiv ℝ φ P with hD
  have hψd : HasFDerivAt ψ (φ P • ((starL' ℝ : ℂ ≃L⋆[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp D + star (φ P) • D) P :=
    hφR.hasFDerivAt.mul hφR.hasFDerivAt.star
  have hψP : ψ P = (Complex.normSq (φ P) : ℂ) := by
    simp only [hψ]; rw [← Complex.mul_conj]; rfl
  have hpos : 0 < Complex.normSq (φ P) := Complex.normSq_pos.2 (hφ0 P hP)
  have hslit : ψ P ∈ Complex.slitPlane := by
    rw [hψP]; exact Complex.ofReal_mem_slitPlane.2 hpos
  have hlog : HasFDerivAt (fun Q => Complex.log (ψ Q))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (ψ P)⁻¹).restrictScalars ℝ).comp
        (φ P • ((starL' ℝ : ℂ ≃L⋆[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp D + star (φ P) • D)) P :=
    ((Complex.hasStrictDerivAt_log hslit).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp P hψd
  have hL : DifferentiableAt ℝ (fun Q => (Real.log (h Q) : ℂ)) P :=
    Complex.ofRealCLM.differentiableAt.comp P (hh.log (hh0 P hP).ne')
  have heq : (fun Q => (Real.log (h' Q) : ℂ)) =ᶠ[𝓝 P]
      fun Q => (Real.log (h Q) : ℂ) - Complex.log (ψ Q) := by
    filter_upwards [hN] with Q hQ
    have h0 := hφ0 Q hQ
    have hq : 0 < Complex.normSq (φ Q) := Complex.normSq_pos.2 h0
    have hi := hiso Q hQ
    have hn : ‖φ Q‖ ^ 2 = Complex.normSq (φ Q) := (Complex.normSq_eq_norm_sq _).symm
    have hψQ : ψ Q = (Complex.normSq (φ Q) : ℂ) := by
      simp only [hψ]; rw [← Complex.mul_conj]; rfl
    have h'Q : h' Q = h Q / Complex.normSq (φ Q) := by
      rw [← hn, ← hi, mul_div_cancel_right₀]; rw [hn]; exact hq.ne'
    rw [hψQ, ← Complex.ofReal_log hq.le, h'Q, Real.log_div (hh0 Q hQ).ne' hq.ne', Complex.ofReal_sub]
  have hF := (hL.hasFDerivAt.sub hlog).congr_of_eventuallyEq heq
  have hI : D (Complex.I • v) = Complex.I * D v := fderiv_real_I_smul hφ v
  have hφP := hφ0 P hP
  have hsφ : (starRingEnd ℂ) (φ P) ≠ 0 := (map_ne_zero _).2 hφP
  simp only [d10, hF.fderiv, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, ContinuousLinearEquiv.coe_coe,
    starL'_apply, hI, smul_eq_mul, hψ, star_mul', Complex.star_def, map_mul, Complex.conj_I]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
end GlobalTheory.TorsionForm.Gauge
