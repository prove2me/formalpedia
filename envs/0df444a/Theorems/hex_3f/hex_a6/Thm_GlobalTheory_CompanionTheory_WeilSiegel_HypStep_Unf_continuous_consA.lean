-- Prove2me | Theorems.hex_3f.hex_a6.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_continuous_consA
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.continuous_consA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:08:22.966516+00:00
-- url     : https://prove2.me/theorems/3fa6fd28-914c-54b6-b7ea-7066735f8044
-- title:
--   Unf: continuous cons A
-- statement:
--   The Unf construction uses the continuous cons A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperbolicPlaneUnfoldingIntegral.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HyperbolicPlaneUnfoldingIntegral.lean#L36-L44

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_51.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitExtensionFundamentalDomainStatement
import Definitions.hex_f3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFibrationVolumeStatement
import Definitions.hex_b2.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelicStatement
import Definitions.hex_53.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitaryMovesIsotropicFrameStatement
import Definitions.hex_c2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumByFirstVectorStatement
import Definitions.hex_15.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFramesSumByOrbitStatement
import Definitions.hex_9b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumInvariantUnderStabiliserStatement
import Definitions.hex_c3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicFramesUnitaryStableStatement
import Definitions.hex_ec.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPlaneUnfoldingIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.continuous_consA {K : Type} [Zero K] [One K] [TopologicalSpace K] {M n : ℕ} :
    Continuous (fun p : (Fin 1 → Fin n → K) × (Fin n → Fin M → K) => consA p.1 p.2) := by sorry
