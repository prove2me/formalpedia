-- Prove2me | solution 1 for GlobalTheory.GoodPol.exists_generating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:13.979198+00:00
-- url     : https://prove2.me/submissions/a5c913be-2100-4f10-bf1d-a2284e3a9271

import Mathlib
import Definitions.hex_a1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfTriv
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_c6.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionsGenerateSquareBundle
import Definitions.hex_f3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAffineOpenNonzeroLocusOfFibrewiseAmpleStatement
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_e1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecPullNeZero
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_87.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatKernelPolarisationCosetsOverDVRStatement
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_66.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOActExtendDedekind
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_dc.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrincipallyPolarizedCMExtensionDvr
import Theorems.hex_8f.hex_b6.Thm_GlobalTheory_GoodPol_triv_theta_pw
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_6d.hex_92.Thm_GlobalTheory_AmpleCrit_exists_cover_of_pull
import Theorems.hex_fe.hex_69.Thm_GlobalTheory_AmpleCrit_pull_pw_eq
import Theorems.hex_3f.hex_9e.Thm_GlobalTheory_AmpleCrit_pw_pw_eq
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_c5.hex_c7.Thm_GlobalTheory_DvrModel_existsUnique_zpow_mul_sec
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_72.hex_d2.Thm_GlobalTheory_SecPullIso_section_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_3f.hex_15.Thm_GlobalTheory_SquareGenerated_exists_secs_sq_generate
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_isIntegral_of_geometricallyIntegral
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_0d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_idIsoL_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open GlobalTheory GlobalTheory.GoodPol
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
  {A : Over (Sp V)} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {A' : Over (Sp K)} [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L' : LB A'.left}
namespace GlobalTheory.GoodPol
theorem _root_.solution (hA : IsAbelianScheme A) (c : CubicalStr A L) (O F : Type) [CommRing O] [IsDomain O]
    [ValuationRing O] [Field F] [IsAlgClosed F] [Algebra O F] [IsFractionRing O F] (g : V →+* O) [IsLocalHom g]
    (hg : Function.Injective g)
    (ha : Out.RelAmple (Over.mk (pullback.snd A.hom (spMap (algebraMap V K))))
      (L.L.pull (pullback.fst A.hom (spMap (algebraMap V K))))) :
    ∃ (d m : ℕ) (u : Fin (m + 1) → LB.Sec (pw L.L d)), 1 ≤ d ∧ ⨆ i, Out.nonzeroLocus (u i) = ⊤ := by
  have hL := L.isLB
  have := hA.smooth
  have := hA.proper
  have := hA.geomConnected
  have := grpObj_geometricallyIntegral_of_smooth _ A
  obtain ⟨d, hd, n, s, hs, -⟩ := (Unif.relAmple_iff_veryAmpleBy K _ _ (pull_isLB hL _)).1 ha
  have hH := isLB_pw hL d
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hK := IsPullback.of_hasPullback A.hom (spMap (algebraMap V K))
  have hk := IsPullback.of_hasPullback A.hom (spMap (IsLocalRing.residue V))
  have := DvrModel.isIntegral_of_geometricallyIntegral hK
  have := DvrModel.isIntegral_of_geometricallyIntegral hk
  have hσ : ∃ (σ : LB.Sec ((pw L.L d).pull (pullback.fst A.hom (spMap (algebraMap V K))))) (k : _), σ.f k ≠ 0 := by
    rw [AmpleCrit.pull_pw_eq]
    obtain ⟨x⟩ : Nonempty ↥(pullback A.hom (spMap (algebraMap V K))) := inferInstance
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show x ∈ ⨆ i, Out.nonzeroLocus (s i) by rw [hs]; trivial)
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hi
    refine ⟨s i, k, fun e => ?_⟩
    rw [e, Scheme.basicOpen_zero] at hk
    exact hk
  obtain ⟨σ, hσ⟩ := hσ
  obtain ⟨-, ⟨t, -, a, x, hx, hxa⟩, -⟩ := DvrModel.existsUnique_zpow_mul_sec hK hk hϖ hH σ hσ
  have hflat : g.Flat := by
    letI := g.toAlgebra
    have : Module.IsTorsionFree V O := Module.isTorsionFree_iff_algebraMap_injective.2 hg
    exact (inferInstance : Module.Flat V O)
  have : Surjective (spMap g) := by
    letI := g.toAlgebra
    have : Module.Flat V O := hflat
    have : IsLocalHom (algebraMap V O) := ‹_›
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := V) (B := O)
    exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := V) (B := O)⟩
  let B : Over (Sp O) := (Over.pullback (spMap g)).obj A
  let π : B.left ⟶ A.left := pullback.fst A.hom (spMap g)
  have h : IsGrpPullback B A (spMap g) π := isGrpPullback_pullback A _
  have hB := PolPull.isAbelianScheme_of_isGrpPullback hA h
  have := hB.comm
  have : Surjective π := MorphismProperty.of_isPullback (P := @Surjective) h.1.flip inferInstance
  obtain ⟨hLB, hr, ⟨c', -⟩, -⟩ := Out.CubePf.cubePull _ _ A B (cubeMapOf h) L c
  have cube : Triv (Theta B ((pw L.L d).pull π)) := by
    rw [AmpleCrit.pull_pw_eq]
    exact triv_theta_pw hLB ⟨c'.t, c'.isGen⟩ d
  obtain ⟨⟨t', ht', -⟩, H⟩ := SecPullIso.section_pull _ _ π _ _ _ hH (pull_isLB hH π)
    (Out.CubePf.idIsoL_isGen (pull_isLB hH π)) t
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.hom) (g := spMap g) x
    (IsLocalRing.closedPoint O) (hx.trans (IsLocalRing.comap_closedPoint g).symm)
  have hu := SquareGenerated.exists_secs_sq_generate O F B hB _ (pull_isLB hH π) cube t'
    ⟨z, by rw [H t' ht']; exact (congrArg (· ∈ Out.nonzeroLocus t) hz₁).mpr (TopologicalSpace.Opens.mem_iSup.2 ⟨a, hxa⟩),
      hz₂⟩
  rw [← AmpleCrit.pull_pw_eq, AmpleCrit.pw_pw_eq, show (d : ℤ) * 2 = ((d * 2 : ℕ) : ℤ) by push_cast; rfl] at hu
  obtain ⟨m, u, hu⟩ := hu
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  obtain ⟨m', u', hu'⟩ := AmpleCrit.exists_cover_of_pull g hflat A.hom π B.hom h.1 (isLB_pw hL _) u hu
  exact ⟨d * 2, m', u', by omega, hu'⟩
end GlobalTheory.GoodPol
