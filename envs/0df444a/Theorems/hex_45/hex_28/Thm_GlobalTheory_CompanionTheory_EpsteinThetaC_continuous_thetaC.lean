-- Prove2me | Theorems.hex_45.hex_28.Thm_GlobalTheory_CompanionTheory_EpsteinThetaC_continuous_thetaC
-- name    : GlobalTheory.CompanionTheory.EpsteinThetaC.continuous_thetaC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:53:47.652483+00:00
-- url     : https://prove2.me/theorems/4528ccc5-0e5c-5a4d-98ea-be9e84e8fffd
-- title:
--   Epstein Theta C: continuous theta C
-- statement:
--   The Epstein Theta C construction uses the continuous theta C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousTranslatedIntegrand.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousTranslatedIntegrand.lean#L35-L44

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
import Definitions.hex_48.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTranslatedIntegrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinThetaC
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpsteinThetaC.continuous_thetaC {F : (ι → 𝔸[k]) → ℂ} (hF : F ∈ schwartzBruhatPi k ι) :
    Continuous (thetaC F : GL ι 𝔸[k] → ℂ) := by sorry
