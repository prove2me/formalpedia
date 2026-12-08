-- Prove2me | solution 2 for GlobalTheory.OneBasis.near_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:36:41.653097+00:00
-- url     : https://prove2.me/submissions/815206c7-a5fd-4dad-b631-d00dec480789

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_7b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDetStatement
import Definitions.hex_32.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPlaceCentredClosedPointDetectsUnitsStatement
import Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalExtContainingAlgebraicElementsStatement
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ShortestRepresentativesFormSumDependsOnLatticeStatement
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfFormStatement
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocusStatement
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelTraitExtensionPolarisedFlatBundleIsoStatement
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidifiedPolarisedFibreAtFieldPointStatement
import Definitions.hex_8c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaBasisAfterEveryFieldExtensionStatement
import Definitions.hex_f9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionPowerCalculusGeometricFibreStatement
import Definitions.hex_be.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidifiedBundleTwoPullbacksCompareStatement
import Definitions.hex_2f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValuedStatement
import Definitions.hex_32.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TraitSectionBasisDescendsFiniteDvrExtensionStatement
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisRecombinationInvertibleMatrixTraitStatement
import Definitions.hex_08.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarizedAbelianValueTableMapsUnderBaseChangeStatement
import Definitions.hex_5a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisAtTraitVsGenericBasisStatement
import Definitions.hex_07.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTableLatticeIntegralFamiliesStatement
import Definitions.hex_db.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeIffOfFinite
import Theorems.hex_5c.hex_98.Thm_GlobalTheory_OneBasis_mem_iff_of_valOver
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_65.hex_fc.Thm_GlobalTheory_IntegralJets_one_le_pow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_2e.hex_92.Thm_GlobalTheory_OneBasis_exists_valuationSubring
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_35.hex_61.Thm_GlobalTheory_T_exists_adaptedBasis_at_trait_vs_generic_basis
import Theorems.hex_50.hex_de.Thm_GlobalTheory_T_polarizedAbelian_valueTable_maps_under_baseChange
import Theorems.hex_b0.hex_0e.Thm_GlobalTheory_T_rigidified_bundle_two_pullbacks_compare
import Theorems.hex_dd.hex_dd.Thm_GlobalTheory_T_thetaTable_algClosed_complete_singleValued
import Theorems.hex_02.hex_a0.Thm_GlobalTheory_T_uniformised_table_lattice_integral_families
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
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
import Theorems.hex_ad.hex_ef.Thm_GlobalTheory_adic_base_embeds_valuation_algebraic_closure
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_42.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_genHasVal
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e6.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_H1_JetApproximation_one_le_pow
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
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
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
noncomputable section
open GlobalTheory GlobalTheory.OneBasis
namespace GlobalTheory.OneBasis
theorem _root_.solution (hV : HV) {Z : Scheme.{0}} {G₀ : Over Z} [GrpObj G₀] {L₀ : LB G₀.left} (hL₀ : L₀.IsLB)
    {ρ₀ : LB.Gen (L₀.pull (eSec G₀))} {R : Type} [CommRing R] [IsDomain R] [CharZero R] {x : Sp (FractionRing R) ⟶ Z}
    {A : PolAV (Sp (FractionRing R))} {φ : A.A.left ⟶ G₀.left} {w : LB.Iso A.L (L₀.pull φ)} {ρ}
    (hA : RigPull A.A G₀ x φ w ρ ρ₀) {K : Type} [Field K] [IsAlgClosed K] [Algebra (FractionRing R) K]
    {m n r d C : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (hn : n.Prime) (hn' : Odd n)
    {θ : LB.Sec (LPow G₀ L₀ ((1 : ℕ) : ℤ) (Over.mk x))} {τ : Fin r → LB.Sec (LPow G₀ L₀ ((m ^ 2 : ℕ) : ℤ) (Over.mk x))}
    (hτ : AllBasis G₀ L₀ (m ^ 2) x τ) {θK : SecA A K 1} {τK : Fin r → SecA A K (m ^ 2)}
    (hθK : Thru w 1 (T' := TFK (R := R) K) (T := Over.mk x) (jFK (R := R) K) θ θK)
    (hτK : ∀ i, Thru w (m ^ 2) (T' := TFK (R := R) K) (T := Over.mk x) (jFK (R := R) K) (τ i) (τK i))
    {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V]
    (hc : IsAdicComplete (maximalIdeal V) V) (hmV : IsUnit (m : V)) (hnV : IsUnit (n : V))
    (gam : FractionRing R →+* FractionRing V) {χ : Sp V ⟶ Z} (h : spMap gam ≫ x = jK V ≫ χ)
    (hθ : FrameAt G₀ L₀ 1 x gam χ h (fun _ : Fin 1 => θ))
    {D : DegData V (maximalIdeal V)} {A' : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G)
    (U : Unif (maximalIdeal V) D A' G) {Φ : G.left ⟶ G₀.left} {ω : LB.Iso U.LG.L (L₀.pull Φ)}
    (hω : RigPull G G₀ χ Φ ω U.LG.rig ρ₀) {u₀ : FractionRing R} {u : V} (hu : u ≠ 0) (hu₀ : gam u₀ = algebraMap V _ u)
    (hidx : ∀ (ϖ : V) (Q : D.toPre.X → ℤ) (e : ℕ), Irreducible ϖ → QForm.IsQ D.toPre ϖ Q →
      HasVal ϖ (algebraMap V (FractionRing V) u) e → ∀ (cls : Fin r → D.toPre.X) (mu : ℕ), Adapted (m ^ 2) Q cls mu →
      (d : ℤ) * ∑ i, Q (cls i) = C * e * (m ^ 2 : ℕ)) :
    ∃ (B : Matrix (Fin r) (Fin r) (FractionRing V)) (O : ValuationSubring (AlgebraicClosure (FractionRing V))),
      BasisBy G₀ L₀ (m ^ 2) x gam χ h τ B ∧
      (∀ y, algebraMap (FractionRing V) _ y ∈ O ↔ y ∈ Set.range (algebraMap V (FractionRing V))) ∧
      ∀ σ : K →+* AlgebraicClosure (FractionRing V),
        (∀ y, σ (algebraMap (FractionRing R) K y) = algebraMap (FractionRing V) _ (gam y)) →
        ∃ T', (tab ρ m θK τK).Near (m ^ 2) n d (algebraMap (FractionRing R) K u₀ ^ C) σ O T' (B.map (algebraMap _ _)) := by
  obtain ⟨hL, h₁, h₂, h₃, h₄⟩ := hV
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨v, hv⟩ := GlobalTheory.adic_base_embeds_valuation_algebraic_closure.2 V ϖ hϖ
  choose Q hQ using fun y : D.toPre.X => exists_genHasVal hϖ D.toPre.P.L D.toPre.P.isLB
    (fun _ : PUnit => (D.toPre.c y).left) (fun _ => ptK (D.toPre.c y)) (fun _ => QForm.ptK_eq D.toPre y) (fun _ => -1)
    (D.toPre.psi y) (D.toPre.psi_gen y)
  replace hQ : QForm.IsQ D.toPre ϖ Q := hQ
  obtain ⟨O, hO⟩ := exists_valuationSubring v
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨φ', w', ρ', w₀, th, ϑ, cls, mu, b, τF, s, B, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃⟩ :=
    GlobalTheory.T.exists_adaptedBasis_at_trait_vs_generic_basis hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ _ v hv A' G hG U Z G₀ L₀ hL₀ ρ₀ χ Φ ω hω _ x gam h θ hθ (m ^ 2) r τ hm1 hτ
  refine ⟨B, O, q₃, fun y => (hO _).trans (mem_iff_of_valOver hϖ hv y), fun σ hσ => ⟨tab ρ' m th τF, ?_, ?_, ?_⟩⟩
  · rw [← h] at p₁
    obtain ⟨ψ, ω', c₁, c₂⟩ := GlobalTheory.T.rigidified_bundle_two_pullbacks_compare Z G₀ L₀ hL₀ ρ₀ _ _ x (spMap gam) A.A A'.A A.L A'.L A.isLB A'.isLB φ φ' w w' ρ ρ' hA p₁
    have e : spMap σ ≫ jFK (R := R) K = jFK (R := V) (AlgebraicClosure (FractionRing V)) ≫ spMap gam := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun q => spMap q) (RingHom.ext hσ)
    rw [← e] at p₅ p₆
    exact GlobalTheory.T.polarizedAbelian_valueTable_maps_under_baseChange hL R V gam A A' ψ ω' ρ ρ' c₁ K _ σ hσ m r θK th τK τF
      (c₂ 1 (Over.mk x) (TFK (R := R) K) (TFK (R := V) _) (jFK (R := R) K) (spMap σ) rfl e _ _ _ hθK p₅)
      fun i => c₂ _ (Over.mk x) (TFK (R := R) K) (TFK (R := V) _) (jFK (R := R) K) (spMap σ) rfl e _ _ _ (hτK i) (p₆ i)
  · exact (GlobalTheory.T.thetaTable_algClosed_complete_singleValued hL V A' _ ρ' p₁.2.2.1 m n r hm hn' th τF q₁).2
  · obtain ⟨e, u', hu'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hu hϖ
    have he : HasVal ϖ (algebraMap V (FractionRing V) u) e := ⟨u', by simp [hu', mul_comm]⟩
    refine GlobalTheory.T.uniformised_table_lattice_integral_families hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ _ v hv A' G hG U w₀ ρ' p₂ th ϑ p₃ p₄ m n hm hmV h3 hn hn' hnV O hO r cls
      b τF s _ p₈ p₉ q₁ q₂ d _ ?_
    have e₁ : (d : ℚ) * ∑ i, (Q (cls i) : ℚ) = C * e * (m ^ 2 : ℕ) := by exact_mod_cast hidx ϖ Q e hϖ hQ he cls mu p₇
    have e₂ : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ^ 2 ≠ 0)
    rw [e₁, mul_div_cancel_right₀ _ e₂, map_pow, hσ, hu₀, AddValuation.map_pow, hv _ _ he, ← WithTop.coe_nsmul, nsmul_eq_mul]
    norm_cast
end GlobalTheory.OneBasis
