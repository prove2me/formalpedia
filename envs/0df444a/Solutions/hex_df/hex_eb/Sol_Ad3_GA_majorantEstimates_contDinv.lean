-- Prove2me | solution 1 for Ad3.GA.majorantEstimates.contDinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:51.432671+00:00
-- url     : https://prove2.me/submissions/3225661c-8a6b-4b5a-b9d9-fdc5d231218d

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_c0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThreeStatement
import Definitions.hex_39.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLowerStatement
import Definitions.hex_f6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBoundStatement
import Definitions.hex_e6.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatDoubleCosetEqOfRowDetStatement
import Definitions.hex_2b.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionStatement
import Definitions.hex_25.hex_26.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det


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
open Ad3 Ad3.GA
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[ℚ]
open Ad3.GA.majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace Ad3.GA.majorantEstimates
theorem _root_.solution : Continuous fun m : G3 => (((AdelicGLn.det ℚ 3 m)⁻¹ : (𝔸[ℚ])ˣ) : 𝔸[ℚ]) :=
  Units.continuous_coe_inv.comp (AdelicGLn.continuous_det ℚ 3)
end Ad3.GA.majorantEstimates
