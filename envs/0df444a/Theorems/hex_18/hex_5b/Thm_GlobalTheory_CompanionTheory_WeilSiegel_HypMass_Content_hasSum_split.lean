-- Prove2me | Theorems.hex_18.hex_5b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_Content_hasSum_split
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.hasSum_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:29:11.588077+00:00
-- url     : https://prove2.me/theorems/185bbb53-ad80-598c-8187-3ae4e4bd9ae5
-- title:
--   Content: has Sum split
-- statement:
--   The Content construction uses the has Sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalContentZetaSeries.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalContentZetaSeries.lean#L32-L43

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_d6.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingNormMeasureStatement
import Definitions.hex_68.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralUnramifiedStatement
import Definitions.hex_e5.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrderStatement
import Definitions.hex_92.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.hasSum_split (q : ℝ) (hq : 1 < q) (s : ℕ) (hs : 1 ≤ s) :
    HasSum (fun p : ℕ × ℕ => ((q ^ (p.1 + p.2))⁻¹) ^ s) (((1 - (q ^ s)⁻¹)⁻¹) ^ 2) := by sorry
