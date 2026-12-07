-- Prove2me | solution 1 for Ad3.K.GA.majorantEstimates.compact_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:45.831477+00:00
-- url     : https://prove2.me/submissions/f61513ea-5acf-439b-a967-4b64d90fde24

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_e8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeriesStatement
import Definitions.hex_ba.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBoundStatement
import Definitions.hex_67.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBoundStatement
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientEqOfBottomRowDetAltBis
import Definitions.hex_ad.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionAltBis
import Definitions.hex_9e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdeleStatement
import Definitions.hex_09.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_b1.hex_f1.Thm_GroundTheory_Automorphic_AdelicGLn_isTopologicalGroup
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
open Ad3 Ad3.K Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[K]
open Ad3.K.GA.majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K
namespace Ad3.K.GA.majorantEstimates
theorem _root_.solution {Kc : Set (G3K K)} (hKc : IsCompact Kc) :
    IsCompact ((fun p : G3K K × G3K K => p.1 * p.2⁻¹) '' (Kc ×ˢ ((Reduction.maxCompact : Subgroup (G3K K)) : Set (G3K K)))) := by
  have := AdelicGLn.isTopologicalGroup K 3
  exact (hKc.prod Reduction.isCompact_maxCompact).image (continuous_fst.mul continuous_snd.inv)
end Ad3.K.GA.majorantEstimates
