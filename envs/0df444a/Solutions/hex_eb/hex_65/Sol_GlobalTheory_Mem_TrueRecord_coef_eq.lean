-- Prove2me | solution 1 for GlobalTheory.Mem.TrueRecord.coef_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:53:47.393031+00:00
-- url     : https://prove2.me/submissions/cdbe640e-de80-45ee-9979-273becf31b19

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueInfFam
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_93.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionStarStatement
import Definitions.hex_b0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelicStatement
import Definitions.hex_32.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlaceStatement
import Definitions.hex_d3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLawsStatement
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperationsStatement
import Definitions.hex_81.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbeddingStatement
import Definitions.hex_c9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomainStatement
import Definitions.hex_45.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabiliserSubgroupOutsidePlacesStatement
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeterssonNormSqPosAutomorphicFunctionUnitaryStatement
import Definitions.hex_ad.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinearStatement
import Definitions.hex_88.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitaryStatement
import Definitions.hex_d8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLawsStatement
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompactStatement
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_Mem_TrueRecord_integral_unit
import Theorems.hex_db.hex_62.Thm_GlobalTheory_Mem_TrueRecord_top_NFlag
import Theorems.hex_de.hex_53.Thm_GlobalTheory_Mem_TrueRecord_inv_integrand
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TrueRecord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {θ : InfF D}
variable {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
  (hι : HSpace.IsIsomEmb A B ι) (d : BesDat A B ι)
include hψ hι
namespace GlobalTheory.Mem.TrueRecord
theorem _root_.solution {ν ν' 𝓝 𝓝'} (h1 : ν.IsHaarMeasure) (h2 : IsFundamentalDomain (NFlagQ B d.e) 𝓝 ν) (h3 : ν 𝓝 = 1)
    (k1 : ν'.IsHaarMeasure) (k2 : IsFundamentalDomain (NFlagQ B d.e) 𝓝' ν') (k3 : ν' 𝓝' = 1)
    {F : GA D B → ℂ} (hF : ∀ γ ∈ GQ B, ∀ g, F (γ * g) = F g) (g : GA D B) :
    coef ψ d ν 𝓝 F g = coef ψ d ν' 𝓝' F g := by
  obtain ⟨-, -, -, -, i5, -, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  obtain ⟨j1, j2, j3, j4⟩ := top_NFlag B d.e_iso
  exact integral_unit _ h1 h2 h3 k1 k2 k3 _ (inv_integrand hψ hι d hF g)
end GlobalTheory.Mem.TrueRecord
