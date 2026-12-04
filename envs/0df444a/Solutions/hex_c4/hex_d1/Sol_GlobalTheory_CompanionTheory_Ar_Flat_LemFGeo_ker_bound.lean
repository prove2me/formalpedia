-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo.ker_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:13:02.235626+00:00
-- url     : https://prove2.me/submissions/16f9b935-651a-4050-90c0-7bf0fab9cded

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_74.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelRankBoundNormValuationStatement
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeKernelRankBoundNormStatement
import Definitions.hex_a7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperMultiplicationKernelStatement
import Definitions.hex_6e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteKernelNonzeroStatement
import Definitions.hex_72.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormalGermLocalStatement
import Definitions.hex_35.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientOfPowerFnsStatement
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFnsStatement
import Definitions.hex_ea.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLatticeStatement
import Definitions.hex_28.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientBilinearStatement
import Definitions.hex_9e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometric
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LemFGeo_Tm_apply
import Theorems.hex_57.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LemFGeo_finrank_le_map_add
import Theorems.hex_8e.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LemFGeo_finrank_ker_dualMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
theorem _root_.solution {d d' : ℕ} {L : Type} [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    (P : Matrix (Fin d') (Fin d) k) (ρ ρb A : Matrix (Fin d) (Fin d) k) (ρB ρbB AB : Matrix (Fin d') (Fin d') k)
    (Sa Sb : Module.End k L) (j : L →ₗ[k] (Fin d → k)) (hs : Function.Surjective P.mulVec)
    (hi : Function.Injective j) (hk : ∀ u, P.mulVec u = 0 ↔ u ∈ LinearMap.range j)
    (h1 : P * ρ = ρB * P) (h2 : P * ρb = ρbB * P) (hA : A = P.transpose * AB * P)
    (hja : ∀ v, j (Sa v) = ρ.mulVec (j v)) (hjb : ∀ v, j (Sb v) = ρb.mulVec (j v)) :
    Module.finrank k (LinearMap.ker (Tm ρ ρb A)) ≤
      Module.finrank k (LinearMap.ker Sb) + Module.finrank k (LinearMap.ker (Tm ρB ρbB AB)) +
        Module.finrank k (LinearMap.ker Sa) := by
  obtain ⟨Q, hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hs
  have hQt : Q.transpose * P.transpose = 1 := by rw [← Matrix.transpose_mul, hQ, Matrix.transpose_one]
  have hPj : ∀ v, P.mulVec (j v) = 0 := fun v => (hk _).2 ⟨v, rfl⟩
  have hAj : ∀ v, A.mulVec (j v) = 0 := fun v => by
    rw [hA, ← Matrix.mulVec_mulVec, hPj, Matrix.mulVec_zero]

  let c : ((Fin d → k) × (Fin d → k)) →ₗ[k] Module.Dual k L :=
    LinearMap.dualMap j ∘ₗ (dotProductBilin k k) ∘ₗ LinearMap.snd k _ _
  have hc : ∀ y v, c y v = y.2 ⬝ᵥ j v := fun y v => rfl
  let m : ((Fin d → k) × (Fin d → k)) →ₗ[k] ((Fin d' → k) × (Fin d' → k)) :=
    LinearMap.prodMap (Matrix.toLin' P) (Matrix.toLin' Q.transpose)
  have hm : ∀ y, m y = (P.mulVec y.1, Q.transpose.mulVec y.2) := fun y => by simp [m]
  set K := LinearMap.ker (Tm ρ ρb A) with hK
  have hKy : ∀ y ∈ K, ρ.mulVec y.1 = 0 ∧ ρb.transpose.mulVec y.2 - A.transpose.mulVec y.1 = 0 := by
    intro y hy
    have : Tm ρ ρb A y = 0 := hy
    rw [Tm_apply] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

  have s1 : K.map c ≤ LinearMap.ker (LinearMap.dualMap Sb) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨-, e2⟩ := hKy y hy
    refine LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_)
    show c y (Sb v) = 0
    rw [hc, hjb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have := congrArg (fun w => w ⬝ᵥ j v) e2
    simp only [sub_dotProduct, zero_dotProduct] at this
    have e3 : A.transpose.mulVec y.1 ⬝ᵥ j v = 0 := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hAj, dotProduct_zero]
    rw [e3, sub_zero] at this
    exact this

  have hφ : ∀ y, c y = 0 → P.transpose.mulVec (Q.transpose.mulVec y.2) = y.2 := by
    intro y hy
    refine dotProduct_eq _ _ fun w => ?_
    have e1 : P.mulVec (w - (Q * P).mulVec w) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ, Matrix.one_mul, sub_self]
    obtain ⟨v, hv⟩ := (hk _).1 e1
    have e2 : y.2 ⬝ᵥ (w - (Q * P).mulVec w) = 0 := by
      rw [← hv, ← hc, hy]; rfl
    rw [dotProduct_sub, sub_eq_zero] at e2
    have hT : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) k) (v : Fin a → k) (w : Fin b → k),
        M.transpose.mulVec v ⬝ᵥ w = v ⬝ᵥ M.mulVec w := fun M v w => by
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hT, hT, Matrix.mulVec_mulVec]
    exact e2.symm
  have s2 : (K ⊓ LinearMap.ker c).map m ≤ LinearMap.ker (Tm ρB ρbB AB) := by
    rintro _ ⟨y, ⟨hy, hcy⟩, rfl⟩
    obtain ⟨e1, e2⟩ := hKy y hy
    have hcy' : c y = 0 := hcy
    have e3 := hφ y hcy'
    refine LinearMap.mem_ker.2 ?_
    rw [Tm_apply, hm]
    refine Prod.ext ?_ ?_
    · show ρB.mulVec (P.mulVec y.1) = 0
      rw [Matrix.mulVec_mulVec, ← h1, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_zero]
    · show ρbB.transpose.mulVec (Q.transpose.mulVec y.2) - AB.transpose.mulVec (P.mulVec y.1) = 0
      have e4 : Q.transpose.mulVec (ρb.transpose.mulVec y.2 - A.transpose.mulVec y.1) = 0 := by
        rw [e2, Matrix.mulVec_zero]
      have e5 : ρb.transpose.mulVec y.2 = P.transpose.mulVec (ρbB.transpose.mulVec (Q.transpose.mulVec y.2)) := by
        conv_lhs => rw [← e3]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h2, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
      have e6 : A.transpose.mulVec y.1 = P.transpose.mulVec (AB.transpose.mulVec (P.mulVec y.1)) := by
        rw [hA]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have e7 : ∀ v, Q.transpose.mulVec (P.transpose.mulVec v) = v := fun v => by
        rw [Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]
      rw [e5, e6, Matrix.mulVec_sub, e7, e7] at e4
      exact e4
  have s3 : (K ⊓ LinearMap.ker c) ⊓ LinearMap.ker m ≤
      (LinearMap.ker Sa).map (LinearMap.inl k (Fin d → k) (Fin d → k) ∘ₗ j) := by
    rintro y ⟨⟨hy, hcy⟩, hmy⟩
    have hcy' : c y = 0 := hcy
    have hmy' : m y = 0 := hmy
    rw [hm] at hmy'
    have m1 : P.mulVec y.1 = 0 := congrArg Prod.fst hmy'
    have m2 : Q.transpose.mulVec y.2 = 0 := congrArg Prod.snd hmy'
    have e3 := hφ y hcy'
    rw [m2, Matrix.mulVec_zero] at e3
    obtain ⟨v, hv⟩ := (hk _).1 m1
    obtain ⟨e1, -⟩ := hKy y hy
    refine ⟨v, ?_, Prod.ext (by simpa using hv) (by simpa using e3)⟩
    refine LinearMap.mem_ker.2 (hi ?_)
    rw [hja, hv, e1, map_zero]
  have f1 := finrank_le_map_add K c
  have f2 := finrank_le_map_add (K ⊓ LinearMap.ker c) m
  have g1 := Submodule.finrank_mono s1
  have g2 := Submodule.finrank_mono s2
  have g3 := Submodule.finrank_mono s3
  have g4 := Submodule.finrank_map_le (LinearMap.inl k (Fin d → k) (Fin d → k) ∘ₗ j) (LinearMap.ker Sa)
  rw [finrank_ker_dualMap] at g1
  omega
end GlobalTheory.CompanionTheory.Ar.Flat.LemFGeo
