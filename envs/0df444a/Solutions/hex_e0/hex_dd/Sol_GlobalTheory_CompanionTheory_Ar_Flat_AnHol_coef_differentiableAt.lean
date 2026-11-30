-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.AnHol.coef_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:32:02.235325+00:00
-- url     : https://prove2.me/submissions/b8f60af7-4244-441c-b029-d49814159dba

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFrameOneStatement
import Definitions.hex_0e.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodEigenFrame
import Definitions.hex_c2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodHermitianTypeCompatibilityStatement
import Definitions.hex_79.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FcHoloDetDifferentiableAt
import Definitions.hex_9f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnExponentialFrameMatrix
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_c6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformisedEigenFramesTwo
import Theorems.hex_e8.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_inv_differentiableAt
import Theorems.hex_30.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_exists_rightInverse_of_li
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcHolo_det_differentiableAt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.AnHol
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.AnHol
theorem _root_.solution {r g : ℕ} {κ : Type*}
    (X : (Fin m → ℂ) → Fin r → Fin g → ℂ) (Y : (Fin m → ℂ) → κ → Fin g → ℂ)
    (A : (Fin m → ℂ) → Matrix (Fin r) κ ℂ) (b₀ : Fin m → ℂ)
    (hX : ∀ i, DifferentiableAt ℂ (fun b => X b i) b₀) (hY : ∀ n, DifferentiableAt ℂ (fun b => Y b n) b₀)
    (hli : LinearIndependent ℂ (X b₀))
    (hA : ∀ᶠ b in 𝓝 b₀, ∀ n, Y b n = ∑ i, A b i n • X b i) (i : Fin r) (n : κ) :
    DifferentiableAt ℂ (fun b => A b i n) b₀ := by
  classical
  obtain ⟨N, hN⟩ := exists_rightInverse_of_li (X b₀) hli
  let G : (Fin m → ℂ) → Matrix (Fin r) (Fin r) ℂ := fun b => Matrix.of (X b) * N
  have hG : ∀ i j, DifferentiableAt ℂ (fun b => G b i j) b₀ := fun i j => by
    simp only [G, Matrix.mul_apply, Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun k _ => (differentiableAt_pi.1 (hX i) k).mul_const _
  have hG0 : (G b₀).det ≠ 0 := by simp [G, hN]
  have hdet := (fcHolo_det_differentiableAt G b₀ hG).continuousAt.eventually_ne hG0
  have hZ : ∀ j, DifferentiableAt ℂ (fun b => ∑ k, Y b n k * N k j) b₀ := fun j =>
    DifferentiableAt.fun_sum fun k _ => (differentiableAt_pi.1 (hY n) k).mul_const _
  have hI := inv_differentiableAt G b₀ hG hG0
  have hR : DifferentiableAt ℂ (fun b => ∑ j, (∑ k, Y b n k * N k j) * (G b)⁻¹ j i) b₀ :=
    DifferentiableAt.fun_sum fun j _ => (hZ j).mul (hI j i)
  refine hR.congr_of_eventuallyEq ?_
  filter_upwards [hA, hdet] with b hb hd
  have e1 : ∀ j, ∑ k, Y b n k * N k j = ∑ i', A b i' n * G b i' j := fun j => by
    simp only [hb n, G, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : G b * (G b)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
  simp only [e1, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [_root_.mul_assoc, ← Finset.mul_sum]
  have e3 : ∀ i', ∑ j, G b i' j * (G b)⁻¹ j i = (1 : Matrix (Fin r) (Fin r) ℂ) i' i := fun i' => by
    rw [← e2, Matrix.mul_apply]
  simp [e3, Matrix.one_apply]
end GlobalTheory.CompanionTheory.Ar.Flat.AnHol
