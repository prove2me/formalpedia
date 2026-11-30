-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.anHol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:49.767786+00:00
-- url     : https://prove2.me/submissions/26beb990-396b-43d5-9e1f-4c769f4e6424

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
import Theorems.hex_e0.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_coef_differentiableAt
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_tyPart_differentiableAt
import Theorems.hex_55.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_tyPart_sum_smul
import Theorems.hex_9e.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AnHol_dualMap_eq
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExtendsUnitAt_const_mul
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsFlatAn_const_mul
import Theorems.hex_89.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsUnitAn_const_mul
import Theorems.hex_93.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_directions_of_isEigFrame
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcHolo_det_differentiableAt
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_67.hex_25.Thm_GlobalTheory_HolFrameMatrix_differentiableAt_coord
import Theorems.hex_8c.hex_c8.Thm_GlobalTheory_HolFrameMatrix_dualMap_eq
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HolHom_holAt_of_isHolTo
import Theorems.hex_03.hex_87.Thm_GlobalTheory_HolHom_isHolTo_of_holAt
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_RelExp_isHolTo_of_holAt
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_T_period_hermitian_type_compatibility
import Theorems.hex_1d.hex_74.Thm_GlobalTheory_T_uniformised_eigen_frame_one
import Theorems.hex_48.hex_f4.Thm_GlobalTheory_ThetaValueCont_isHolTo_spMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.AnHol
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (τ τ' : E →+* ℂ) (σ : c.F →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty), IsTypeFn H D.p D.q ty → τ' (H.rt : E) = H.rt0 → (∀ a : 𝓞 E, σ (tauIn c τ a) = τ' (a : E)) → ∀ (e : ∀ i : Fin FU.n, Fin D.p ⊕ Fin D.q → (FU.Di i).La) (ρ : Fin FU.n → ℂ) (Φ : CFn Xo c), (∀ i, LinearIndependent (𝓞 E) (e i)) → (∀ i, IsFlatAn Set.univ τ τ' σ Φ FU i (e i) (ρ i)) → ∀ (R : Type) [CommRing R] (x : Sp R ⟶ Xo.XF c) (vR : Fin D.p → (epsAt (under x) ⟶ Xo.univ.t.G)) (wR : Fin D.q → (epsAt (under x) ⟶ Xo.univ.t.G)) (m : ℕ) (B : Set (Fin m → ℂ)) (ψ : (Fin m → ℂ) → (R →+* ℂ)) (v : ∀ b, Vecs (spMap (ψ b) ≫ x) D.p) (w : ∀ b, Vecs (spMap (ψ b) ≫ x) D.q), IsOpen B → (∀ r, DifferentiableOn ℂ (fun b => ψ b r) B) → (∀ b ∈ B, IsFramed Set.univ τ σ (spMap (ψ b) ≫ x) (v b) (w b) ∧ (∀ a, (v b a).left = spMap (dualMap (ψ b)) ≫ (vR a).left) ∧ ∀ j, (w b j).left = spMap (dualMap (ψ b)) ≫ (wR j).left) → DifferentiableOn ℂ (fun b => Φ (spMap (ψ b) ≫ x) (v b) (w b)) B := by
  intro E _ _ _ H D l Xo c τ τ' σ g ty FU hty hrt hτ e ρ Φ he hflat R _ x vR wR m B ψ v w hB hψ hfr b₀ hb₀
  classical
  refine DifferentiableAt.differentiableWithinAt ?_
  have hev : ∀ t, DifferentiableAt ℂ (fun b => ψ b t) b₀ := fun t => (hψ t).differentiableAt (hB.mem_nhds hb₀)
  have h₁ : IsHolTo B (fun b => spMap (ψ b)) := GlobalTheory.ThetaValueCont.isHolTo_spMap hB ψ hψ
  have h₂ : IsHolTo B (fun b => spMap (ψ b) ≫ under x) :=
    GlobalTheory.HolHom.isHolTo_of_holAt hB fun z hz => (GlobalTheory.HolHom.holAt_of_isHolTo h₁ hz).comp _
  have hov : ∀ b ∈ B, (spMap (ψ b) ≫ under x) ≫ Xo.s =
      spMap (σ.comp (IntermediateField.inclusion c.le).toRingHom) := fun b hb => by
    have h := (hfr b hb).1.1
    have h' := congrArg (· ≫ spMap (IntermediateField.inclusion c.le).toRingHom) h
    simp only [Category.assoc] at h'
    simp only [under, Category.assoc]
    rw [pullback.condition, h']
    simp [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨B', i, P, hB', hb', hsub, hP, hu⟩ :=
    FU.lift m B (fun b => spMap (ψ b) ≫ under x) hB hov h₂ b₀ hb₀
  have hun : ∀ b ∈ B', under (spMap (ψ b) ≫ x) = FU.u i (P b) := fun b hb => by
    rw [hu b hb]; simp only [under, Category.assoc]
  have hc : ∀ a : 𝓞 E, (σ.comp (tauIn c (ComplexEmbedding.conjugate τ))) a =
      ComplexEmbedding.conjugate τ' (a : E) := by
    intro a
    have h1 : tauIn c (ComplexEmbedding.conjugate τ) a = tauIn c τ (H.bar a) := by
      apply Subtype.ext
      show ComplexEmbedding.conjugate τ (a : E) = τ ((H.bar a : 𝓞 E) : E)
      rw [H.bar_eq, IsCMField.complexEmbedding_complexConj]
      rfl
    show σ (tauIn c (ComplexEmbedding.conjugate τ) a) = _
    rw [h1, hτ, H.bar_eq, IsCMField.complexEmbedding_complexConj]
    rfl
  choose! xx hxx using fun b (hb : b ∈ B') =>
    (GlobalTheory.T.uniformised_eigen_frame_one E H D l Xo c τ τ' σ g ty FU hty hrt hτ i (e i) (P b) _ (v b) (w b) (he i) (hP.1 b hb)
      (hun b hb) (hfr b (hsub hb)).1).exists
  have hVW : ∀ b ∈ B', LinearIndependent ℂ (xx b).1 ∧
      (∀ z, tyPart ty τ' z ∈ Submodule.span ℂ (Set.range (xx b).1)) ∧ LinearIndependent ℂ (xx b).2.1 := by
    intro b hb
    obtain ⟨-, -, hv, hw⟩ := (hfr b (hsub hb)).1
    obtain ⟨V, hVd, hVl, hVs⟩ := exists_directions_of_isEigFrame E H D l Xo _ g ty FU i (P b) _
      (σ.comp (tauIn c τ)) τ' D.p (v b) (hP.1 b hb) (hun b hb) hτ hv
    obtain ⟨W, hWd, hWl, -⟩ := exists_directions_of_isEigFrame E H D l Xo _ g ty FU i (P b) _
      _ (ComplexEmbedding.conjugate τ') D.q (w b) (hP.1 b hb) (hun b hb) hc hw
    have eV : (xx b).1 = V := funext fun a => (hVd a _).1 ((hxx b hb).1 a)
    have eW : (xx b).2.1 = W := funext fun a => (hWd a _).1 ((hxx b hb).2.1 a)
    rw [eV, eW]
    exact ⟨hVl, hVs, hWl⟩
  have hnb : ∀ᶠ b in 𝓝 b₀, b ∈ B' := hB'.mem_nhds hb'

  have hVd : ∀ a, DifferentiableAt ℂ (fun b => (xx b).1 a) b₀ := fun a =>
    GlobalTheory.HolFrameMatrix.differentiableAt_coord FU i (vR a).left ψ hB' hP (fun b => (xx b).1 a) (fun b hb => by
      have := (hxx b hb).1 a
      rw [(hfr b (hsub hb)).2.1 a, dualMap_eq] at this
      exact this) hb' hev
  have hWd : ∀ a, DifferentiableAt ℂ (fun b => (xx b).2.1 a) b₀ := fun a =>
    GlobalTheory.HolFrameMatrix.differentiableAt_coord FU i (wR a).left ψ hB' hP (fun b => (xx b).2.1 a) (fun b hb => by
      have := (hxx b hb).2.1 a
      rw [(hfr b (hsub hb)).2.2 a, dualMap_eq] at this
      exact this) hb' hev
  have hPd : ∀ n, DifferentiableAt ℂ (fun b => P b (e i n)) b₀ := fun n =>
    (hP.2 (e i n)).differentiableAt (hB'.mem_nhds hb')

  have hBd : ∀ j n, DifferentiableAt ℂ (fun b => (xx b).2.2.2.1 j n) b₀ := fun j n =>
    coef_differentiableAt (fun b => (xx b).2.1)
      (fun b n => tyPart ty (ComplexEmbedding.conjugate τ') (P b (e i n))) (fun b => (xx b).2.2.2.1) b₀ hWd
      (fun n => tyPart_differentiableAt ty _ _ b₀ (hPd n)) (hVW b₀ hb').2.2
      (by filter_upwards [hnb] with b hb n using (hxx b hb).2.2.1 n) j n
  obtain ⟨Hm, hHh, -, hHi⟩ := id (hP.1 b₀ hb').2.2.2.2
  obtain ⟨-, -, hd⟩ := GlobalTheory.T.period_hermitian_type_compatibility E H (FU.Di i) g ty (P b₀) Hm (hP.1 b₀ hb') hHh hHi
  have hcard : Fintype.card (Fin D.p ⊕ Fin D.q) = (FU.Di i).p + (FU.Di i).q := by
    rw [(FU.sig i).1, (FU.sig i).2]; simp
  let S : Matrix (Fin D.p ⊕ Fin D.q) (Fin D.p ⊕ Fin D.q) ℂ :=
    Matrix.of fun m n => τ' (sesq (FU.Di i) (e i m) (e i n))
  have hS : S.det ≠ 0 := by
    have := hd 0 _ (e i) hcard (he i)
    have h2 : S = (Matrix.of fun m n => sesq (FU.Di i) (e i m) (e i n)).map τ' := rfl
    rw [h2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero τ').2 this
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have hFe : ∀ b ∈ B', (xx b).2.2.1 = (xx b).2.2.2.1 * S⁻¹ := fun b hb => by
    have : (xx b).2.2.1 * S = (xx b).2.2.2.1 := by
      ext j n
      rw [Matrix.mul_apply]
      exact (hxx b hb).2.2.2.1 j n
    rw [← this, Matrix.mul_nonsing_inv_cancel_right _ _ hSu]
  have hFd : ∀ j n, DifferentiableAt ℂ (fun b => (xx b).2.2.1 j n) b₀ := fun j n => by
    have : DifferentiableAt ℂ (fun b => ((xx b).2.2.2.1 * S⁻¹) j n) b₀ := by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun k _ => (hBd j k).mul_const _
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hnb] with b hb
    rw [hFe b hb]

  choose! A hA using fun b (hb : b ∈ B') (n : Fin D.p ⊕ Fin D.q) =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 ((hVW b hb).2.1 (P b (e i n)))
  let Am : (Fin m → ℂ) → Matrix (Fin D.p) (Fin D.p ⊕ Fin D.q) ℂ := fun b => Matrix.of fun k n => A b n k
  have hAd : ∀ k n, DifferentiableAt ℂ (fun b => Am b k n) b₀ := fun k n =>
    coef_differentiableAt (fun b => (xx b).1) (fun b n => tyPart ty τ' (P b (e i n))) Am b₀ hVd
      (fun n => tyPart_differentiableAt ty _ _ b₀ (hPd n)) (hVW b₀ hb').1
      (by filter_upwards [hnb] with b hb n using (hA b hb n).symm) k n
  have hexp : ∀ b ∈ B', ∀ (C : Matrix (Fin D.p) (Fin D.p ⊕ Fin D.q) ℂ) (a : Fin D.p),
      tyPart ty τ' (∑ m, C a m • P b (e i m)) = ∑ k, (Am b * C.transpose) k a • (xx b).1 k := by
    intro b hb C a
    rw [tyPart_sum_smul]
    simp_rw [← hA b hb, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Am, mul_comm]
  obtain ⟨C₀, hC₀⟩ := (hxx b₀ hb').2.2.2.2.2.1
  have hM0 : Am b₀ * C₀.transpose = 1 := by
    ext k a
    have h1 := hexp b₀ hb' C₀ a
    rw [hC₀ a] at h1
    have h2 := Fintype.linearIndependent_iff.1 (hVW b₀ hb').1
      (fun k => (Am b₀ * C₀.transpose) k a - (1 : Matrix (Fin D.p) (Fin D.p) ℂ) k a)
      (by simp [sub_smul, Finset.sum_sub_distrib, ← h1, Matrix.one_apply]) k
    exact sub_eq_zero.1 h2
  let M : (Fin m → ℂ) → Matrix (Fin D.p) (Fin D.p) ℂ := fun b => Am b * C₀.transpose
  have hMd : ∀ k a, DifferentiableAt ℂ (fun b => M b k a) b₀ := fun k a => by
    simp only [M, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun n _ => (hAd k n).mul_const _
  have hM0' : (M b₀).det ≠ 0 := by simp [M, hM0]
  have hMe := (fcHolo_det_differentiableAt M b₀ hMd).continuousAt.eventually_ne hM0'
  have hMi := inv_differentiableAt M b₀ hMd hM0'
  let Cb : (Fin m → ℂ) → Matrix (Fin D.p) (Fin D.p ⊕ Fin D.q) ℂ := fun b => (C₀.transpose * (M b)⁻¹).transpose
  have hCd : ∀ a n, DifferentiableAt ℂ (fun b => Cb b a n) b₀ := fun a n => by
    simp only [Cb, Matrix.transpose_apply, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => (hMi k a).const_mul _
  have hlift : ∀ᶠ b in 𝓝 b₀, b ∈ B' ∧ ∀ a, tyPart ty τ' (∑ m, Cb b a m • P b (e i m)) = (xx b).1 a := by
    filter_upwards [hnb, hMe] with b hb hdet
    refine ⟨hb, fun a => ?_⟩
    have h1 : Am b * (Cb b).transpose = 1 := by
      simp only [Cb, Matrix.transpose_transpose]
      rw [← Matrix.mul_assoc]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
    rw [hexp b hb, h1]
    simp [Matrix.one_apply]

  let Dt : (Fin m → ℂ) → ℂ := fun b => (Matrix.fromRows (Cb b) (xx b).2.2.1).det
  have hDd : DifferentiableAt ℂ Dt b₀ := by
    refine fcHolo_det_differentiableAt (fun b => Matrix.fromRows (Cb b) (xx b).2.2.1) b₀ fun r n => ?_
    rcases r with r | r
    · simpa using hCd r n
    · simpa using hFd r n
  have hDe : ∀ᶠ b in 𝓝 b₀, b ∈ B' ∧ Dt b = (xx b).2.2.2.2 := by
    filter_upwards [hlift] with b hb
    exact ⟨hb.1, (hxx b hb.1).2.2.2.2.2.2 _ hb.2⟩
  have hD0 : Dt b₀ ≠ 0 := by
    rw [hDe.self_of_nhds.2]
    exact (hxx b₀ hb').2.2.2.2.1
  have hq : DifferentiableAt ℂ (fun b => ρ i / Dt b) b₀ := by
    simp only [div_eq_mul_inv]
    exact hDd.fun_inv hD0 |>.const_mul _
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [hlift, hDe] with b hb hb'
  have hne : Dt b ≠ 0 := by
    rw [hb'.2]
    exact (hxx b hb.1).2.2.2.2.1
  have hfl := hflat i (P b) _ (v b) (w b) (xx b).1 (xx b).2.1 (Cb b) (xx b).2.2.1 (xx b).2.2.2.1 (hP.1 b hb.1)
    (hun b hb.1) (hfr b (hsub hb.1)).1 (hxx b hb.1).1 (hxx b hb.1).2.1 hb.2 (hxx b hb.1).2.2.1
    (hxx b hb.1).2.2.2.1
  rw [eq_div_iff hne]
  exact hfl
end GlobalTheory.CompanionTheory.Ar.Flat
