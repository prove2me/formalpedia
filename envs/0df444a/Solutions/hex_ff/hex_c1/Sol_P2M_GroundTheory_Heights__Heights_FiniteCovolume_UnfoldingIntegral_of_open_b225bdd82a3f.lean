-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_of_open_b225bdd82a3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:07:25.665765+00:00
-- url     : https://prove2.me/submissions/2c5f46ba-c9c9-49ac-8d2b-47ebe9894c4a

import Mathlib
import Definitions.hex_c1.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Assembly
import Definitions.hex_c3.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PReducedBasisBound
import Definitions.hex_35.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchCovolumeBound
import Definitions.hex_d7.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoordEmbedBasis
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PIntegralFormCovolume
import Definitions.hex_e8.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PTraceHermNondegenerate
import Definitions.hex_eb.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualLatticeMultiple
import Definitions.hex_88.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PCoordLatticeFullRank
import Definitions.hex_0d.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantTransport
import Definitions.hex_e3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementExtension
import Definitions.hex_e2.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineNormalForm
import Definitions.hex_1c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PComplementLattice
import Definitions.hex_f7.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldAlongSubgroup
import Definitions.hex_93.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHaarParabolicCoordinates
import Definitions.hex_01.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PStabilizerCovolume
import Definitions.hex_f1.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLatticePointsBelowFinite
import Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
import Definitions.hex_81.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDoubleCosetCovolume
import Definitions.hex_e5.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_OfUnfolding
import Theorems.hex_1a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_of_open_4d2afbae6ea2
import Theorems.hex_89.hex_77.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CovolumeFiniteBelow_of_open_53f360bdfdb8
import Theorems.hex_6b.hex_56.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerCovolumeFinite_of_open_127a3f2f9b73
import Theorems.hex_a5.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdaptedReduction_full_of_71891f760cea
import Theorems.hex_1f.hex_98.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdaptedReduction_proof_1cd2a45cdb0c
import Theorems.hex_98.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicCovolumeFinite_full_of_392476b376d5
import Theorems.hex_46.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicCovolumeFinite_proof_ee0a0cdb2fac
import Theorems.hex_1b.hex_31.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb
import Theorems.hex_71.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchCovolumeBound_proof_ea3ff70f6ee5
import Theorems.hex_5c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchInvariant_proof_c3cce6e49c61
import Theorems.hex_04.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchLatticeDiscrete_proof_fb679be34432
import Theorems.hex_79.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArchimedeanUnitaryEquiv_proof_25d4b4cbb279
import Theorems.hex_46.hex_69.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ArithmeticCovolumeFinite_proof_3bb26052265c
import Theorems.hex_56.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedGenerators_proof_05a02d77ca4f
import Theorems.hex_84.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedIndexSubgroupsFinite_proof_d47a3a3c2955
import Theorems.hex_dc.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_BoundedInverseCompact_proof_286c88a5bb3c
import Theorems.hex_9d.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoeffLatticeBasis_proof_f51436b10350
import Theorems.hex_db.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementExtension_proof_b489f5d0bce6
import Theorems.hex_2c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementForm_proof_bdb227fda16c
import Theorems.hex_b5.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ComplementLattice_proof_1c65f8cd215a
import Theorems.hex_8f.hex_61.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CongruenceUnitsFiniteIndex_proof_eec00df32b44
import Theorems.hex_3b.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoordEmbedBasis_proof_0ebb0c03bf39
import Theorems.hex_bd.hex_28.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_CoordLatticeFullRank_proof_2e8df524b479
import Theorems.hex_c9.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DiscreteFundamentalDomain_proof_acd672081314
import Theorems.hex_05.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DoubleCosetCovolume_proof_725d3a3e6c3f
import Theorems.hex_d1.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_DualLatticeMultiple_proof_499a36cc5a42
import Theorems.hex_b0.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflectionMaps_proof_a091c329dbe0
import Theorems.hex_98.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenReflection_proof_0d7973f3a77a
import Theorems.hex_a2.hex_11.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_EigenspacesOrthogonal_proof_a9492236de26
import Theorems.hex_4b.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramAtData_proof_6f69e474274d
import Theorems.hex_0a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GramDetermines_proof_79ef8cd0a48a
import Theorems.hex_b6.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HaarParabolicCoordinates_proof_c5f720c5feb9
import Theorems.hex_9d.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermAtPlace_proof_4b36a3148377
import Theorems.hex_57.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HyperbolicPairTransitive_proof_92693f740236
import Theorems.hex_e3.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IdealClassesFinite_proof_91676186b289
import Theorems.hex_62.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IndexLeDet_proof_4528185bce26
import Theorems.hex_81.hex_77.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegerSmallAtPlaces_proof_9e12b04b2c82
import Theorems.hex_bf.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFamilyBound_proof_7a4c2f6a6300
import Theorems.hex_04.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IntegralFormCovolume_proof_30b87a3181e1
import Theorems.hex_4b.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicScaling_proof_25d91be13206
import Theorems.hex_36.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_IsotropicSplit_proof_00d53b2dc66f
import Theorems.hex_1a.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_KTransitive_proof_f512545d214c
import Theorems.hex_ce.hex_62.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticeOrbitsFinite_proof_7aa74a0582e3
import Theorems.hex_36.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LatticePointsBelowFinite_proof_869990a84eb7
import Theorems.hex_d2.hex_88.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenCauchySchwarz_proof_7749004b24fc
import Theorems.hex_23.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LenSq_proof_189de68b9718
import Theorems.hex_28.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineCoeffsFG_proof_53ed2500803f
import Theorems.hex_d9.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexCoeffs_proof_72aef7f7030f
import Theorems.hex_de.hex_45.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineIndexNeZero_proof_a8fe4bc038ad
import Theorems.hex_af.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineNormalForm_proof_273300c6540e
import Theorems.hex_a5.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LinePairOrbitsFinite_full_of_72d1832303c8
import Theorems.hex_37.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LinePairOrbitsFinite_proof_09504d4235de
import Theorems.hex_71.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MahlerCompactness_full_of_9a8bb0d01702
import Theorems.hex_43.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MahlerCompactness_proof_5174a6040fc4
import Theorems.hex_71.hex_26.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantBound_proof_9ec71288b161
import Theorems.hex_c3.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantExists_proof_4b92f33fe38c
import Theorems.hex_dc.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MajorantTransport_proof_514548fba2de
import Theorems.hex_09.hex_18.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_MinkowskiVolumeForm_proof_49d10ac54218
import Theorems.hex_3c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ParabolicDecomposition_proof_8d53759de1b8
import Theorems.hex_c6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_PhaseOnMinus_proof_48d95d45b63d
import Theorems.hex_ed.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ReducedBasisBound_proof_863981f97e76
import Theorems.hex_d8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ScalingLaw_full_of_14702fb0bf6e
import Theorems.hex_f9.hex_95.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ScalingLaw_proof_08e97b3dc7f3
import Theorems.hex_3d.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortVectorIsotropic_proof_e968e09dc108
import Theorems.hex_0d.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_ShortestVectorIndex_proof_79d11cd3cb08
import Theorems.hex_15.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_StabilizerCovolumeFinite_proof_f9484ef5d1d7
import Theorems.hex_7e.hex_50.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TorusIntegralHomogeneous_proof_e9e3b395e12d
import Theorems.hex_bf.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_TraceHermNondegenerate_proof_d7dac07170ad
import Theorems.hex_9e.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldAlongSubgroup_proof_8811d6ae2d7b
import Theorems.hex_f5.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldOrbit_proof_05a8d999f3c7
import Theorems.hex_b1.hex_70.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_full_of_cff34521258f
import Theorems.hex_67.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingIntegral_proof_b9fae41b4f39
import Theorems.hex_f2.hex_db.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnfoldingTorus_proof_c2bfd1b3fbdd
import Theorems.hex_a8.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VecAtNeZero_proof_8dea7b49204d
import Theorems.hex_e5.hex_af.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VectorOrbitsFinite_proof_a256cbf4870a
import Theorems.hex_5b.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_VolumeFormIntComb_proof_a5a660311a82
import Theorems.hex_ae.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightPos_proof_4e5108f9db6f
import Theorems.hex_45.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedIndexBound_proof_f3aeb1858a2f
import Theorems.hex_96.hex_be.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedLenSmul_proof_6539913efe84
import Theorems.hex_70.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedNormSq_proof_e276cf8a1735
import Theorems.hex_a3.hex_87.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WeightedSpaceDim_proof_dc1c58ada665
import Theorems.hex_80.hex_54.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_WittPartner_proof_a6df1f660009


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology MeasureTheory IsDedekindDomain
open scoped Pointwise ComplexOrder ENNReal NumberField.AdeleRing
noncomputable section
universe u
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable
    (hAU : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), ArchUnimodular.Statement h v)
    (hMS : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), MajorantStabCompact.Statement h v)
    (hLS : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), LineStabHaar.Statement h v)
    (hSD : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W) (x₀ w₀ : W)
      (h' : HermitianForm F E (hypComplement h x₀ w₀)) (m : ℕ)
      (v' : Basis (Fin m) E (hypComplement h x₀ w₀)),
      SemidirectCovering.Statement (vecFixGroup h v x₀) (archUnitary h' v') (unipRadical h v x₀))
    (hSL : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), StabilizerLevi.Statement h v)
    (hUM : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentModulus.Statement h v)
    (hUC : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W) (n : ℕ) (v : Basis (Fin n) E W), UnipotentCocompact.Statement h v)
    (hCL : ∀ (W : Type u) [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (h : HermitianForm F E W), CongruenceLift.Statement h)
include hAU hMS hLS hSD hSL hUM hUC hCL
variable {W : Type u} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (h : HermitianForm F E W) (v : Basis ι E W)
variable (hSD' : ∀ (x₀ w₀ : W) (h' : HermitianForm F E (hypComplement h x₀ w₀)) (m : ℕ)
      (v' : Basis (Fin m) E (hypComplement h x₀ w₀)),
      SemidirectCovering.Statement (vecFixGroup h v x₀) (archUnitary h' v') (unipRadical h v x₀))
    (hSL' : StabilizerLevi.Statement h v) (hUM' : UnipotentModulus.Statement h v)
    (hUC' : UnipotentCocompact.Statement h v)
include hSD' hSL' hUM' hUC'
variable (hAU' : ArchUnimodular.Statement h v) (hMS' : MajorantStabCompact.Statement h v)
    (hLS' : LineStabHaar.Statement h v)
include hAU' hMS' hLS'
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
namespace UnfoldingIntegral
theorem _root_.solution : UnfoldingIntegral.Statement h v :=
  UnfoldingIntegral.full_of h v (fun _ => UnfoldAlongSubgroup.proof _ _)
    (HaarParabolicCoordinates.of_open h v hAU' hMS' hLS')
    (StabilizerCovolumeFinite.of_open hAU hMS hLS hSD hSL hUM hUC hCL h v hSD' hSL' hUM' hUC')
end UnfoldingIntegral
end GroundTheory.Heights₂.Heights.FiniteCovolume
