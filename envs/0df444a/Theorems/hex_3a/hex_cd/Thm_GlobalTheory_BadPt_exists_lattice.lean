-- Prove2me | Theorems.hex_3a.hex_cd.Thm_GlobalTheory_BadPt_exists_lattice
-- name    : GlobalTheory.BadPt.exists_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:14:34.996448+00:00
-- url     : https://prove2.me/theorems/3acd02ac-54d6-513d-b19c-3d2f2c97f4d3
-- title:
--   Bad Pt: exists lattice
-- statement:
--   The Bad Pt construction uses the exists lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericIsogenyExtension.lean#L127-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericIsogenyExtension.lean#L127-L184

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_c1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsTo
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionCompleteToDvrStatement
import Definitions.hex_61.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionOverCodimOnePointsStatement
import Definitions.hex_17.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationVectorBundleAbelianPullbackStatement
import Definitions.hex_51.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplecticStatement
import Definitions.hex_bd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibreStatement
import Definitions.hex_1f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleHomDualExtendsIntegralStatement
import Definitions.hex_34.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleWeilPairingIntegralExtensionStatement
import Definitions.hex_d7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionLagrangianSignStatement
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleEndomorphismCommuteExtensionStatement
import Definitions.hex_1b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianExtensionAbelianGenericHenselianStatement
import Definitions.hex_18.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleTowerBaseChangeMapExistsStatement
import Definitions.hex_a0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleInclusionCompatibleTowersStatement
import Definitions.hex_fc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeCharPStatement
import Definitions.hex_b3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingExistsOfCubeTheoremStatement
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAntisymmetricOfSymmetricStatement
import Definitions.hex_66.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAdjointEndomorphismStatement
import Definitions.hex_e3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleBaseChangeIsoSemiabelianStatement
import Definitions.hex_18.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPolarizationFormPrimitiveStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualBaseChange
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCorrFormPullTensorForm
import Definitions.hex_0c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericIsogenyExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_4c.hex_74.Thm_GlobalTheory_Published_DeRhamVectorExtension_Family_Natural_primPull
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory.Cris (dp0)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
set_option maxHeartbeats 600000

theorem GlobalTheory.BadPt.exists_lattice (hX : CovTop.HypothesesXH) (hB : Published.BarsottiTateDieudonne) (h5 : Published.AbelianDeRham)
    (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (K : Type) [Field K]
    [Algebra R K] [IsFractionRing R K] [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (hK : (p : K) = 0) (G : Over (Sp R)) [GrpObj G]
    (A : Over (Sp K)) [GrpObj A] (φ : A.left ⟶ G.left) (hG : IsSemiAbelian G) (hA : IsAbelianScheme A)
    (hφ : IsGrpPullback A G (spMap (algebraMap R K)) φ) (P : LB (A ⊗ A).left) (hP : IsDual A A P)
    (hs : LBIso (swap P) P) (ψ : HdR A →ₗ[K] HdR A →ₗ[K] K) (β : primDR A →ₗ[K] HdR A)
    (hψ : IsCorrForm (dp0 K) (𝟙 _) A A P ψ) (hβ : ∀ s y, ψ (β s) y = y s)
    [Module R (primDR A)] [IsScalarTower R K (primDR A)] :
    ∃ Λ : Submodule R (primDR A), Λ.FG ∧ IsAdapted β (PrimitiveSubmodule A) (intForms G A φ) Λ ∧
      IsAdapted β (conjDR p K hK A) (Submodule.span R (frobDR p K hK A ''
        (LinearMap.BilinForm.dualSubmodule β (intForms G A φ) : Set (primDR A)))) Λ ∧
      ∀ (f f' : G ⟶ G) (u u' : A ⟶ A) [IsMonHom f] [IsMonHom f'] [IsMonHom u] [IsMonHom u'],
        u.left ≫ φ = φ ≫ f.left → u'.left ≫ φ = φ ≫ f'.left →
        LBIso (ev P (fst A A ≫ u) (snd A A)) (ev P (fst A A) (snd A A ≫ u')) →
        ∀ s ∈ Λ, primPull (dp0 K) (𝟙 _) u s ∈ Λ := by sorry
