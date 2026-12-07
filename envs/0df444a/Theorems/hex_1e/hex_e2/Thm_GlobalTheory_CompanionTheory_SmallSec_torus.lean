-- Prove2me | Theorems.hex_1e.hex_e2.Thm_GlobalTheory_CompanionTheory_SmallSec_torus
-- name    : GlobalTheory.CompanionTheory.SmallSec.torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:20.937794+00:00
-- url     : https://prove2.me/theorems/1ee2ebd1-c527-5e33-a7f7-6ae9e40f9d24
-- title:
--   Small Sec: torus
-- statement:
--   The Small Sec construction uses the torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWhittakerSupportedNearOne.lean#L26-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWhittakerSupportedNearOne.lean#L26-L46

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_27.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTrivialOnPrincipal
import Definitions.hex_7a.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEqOneOfSubOneMemValBallPos
import Definitions.hex_20.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorIsLocallyConstant
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneSubInvMemIff
import Definitions.hex_ba.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumesNeZero
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfIsStd
import Definitions.hex_f6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PFTSecFunOfNotMem
import Definitions.hex_c5.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusOfSubOne
import Definitions.hex_b8.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemCongruenceSubgroupOfEntries
import Definitions.hex_4b.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWhittakerSupportedNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec

theorem GlobalTheory.CompanionTheory.SmallSec.torus : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ ν : Fˣ →* ℂˣ, IsUnit1 ν → ∀ n₀ : ℕ,
  ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n ∧ ∃ φ ∈ GodementSectionLocal.schwartzBruhat2 F, ∃ C : ℂ, C ≠ 0 ∧
    (∀ a : Fˣ, (a : F) - 1 ∈ valBall F (n : ℤ) → W2 ψ ν ν⁻¹ φ (dg2 a 1) = C) ∧
    (∀ a : Fˣ, (a : F) - 1 ∉ valBall F (n : ℤ) → W2 ψ ν ν⁻¹ φ (dg2 a 1) = 0) := by sorry
