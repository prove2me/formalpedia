-- Prove2me | Theorems.hex_20.hex_a8.Thm_P2M_Ad3_K_GA_majorantEstimates_det_ne_zero__284426da9117
-- name    : P2M_Ad3_K_GA_majorantEstimates_det_ne_zero__284426da9117
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:47.772041+00:00
-- url     : https://prove2.me/theorems/20a81ac0-d157-520e-be6c-ac449871a641
-- title:
--   P2 M Ad3 K GA majorant Estimates det ne zero  284426da9117: P2 M Ad3 K GA majorant Estimates det ne zero  284426da9117
-- statement:
--   The P2 M Ad3 K GA majorant Estimates det ne zero  284426da9117 construction uses the P2 M Ad3 K GA majorant Estimates det ne zero  284426da9117 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L400-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L400-L401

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

theorem P2M_Ad3_K_GA_majorantEstimates_det_ne_zero__284426da9117 (γ : GL (Fin 2) K) : (γ : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by sorry

alias «Ad3».«K».«GA».«majorantEstimates».«det_ne_zero'» := P2M_Ad3_K_GA_majorantEstimates_det_ne_zero__284426da9117
