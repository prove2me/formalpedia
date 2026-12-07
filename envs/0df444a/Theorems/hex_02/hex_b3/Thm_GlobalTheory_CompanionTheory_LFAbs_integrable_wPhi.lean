-- Prove2me | Theorems.hex_02.hex_b3.Thm_GlobalTheory_CompanionTheory_LFAbs_integrable_wPhi
-- name    : GlobalTheory.CompanionTheory.LFAbs.integrable_wPhi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:46.987483+00:00
-- url     : https://prove2.me/theorems/02b38213-7781-59e9-8348-4b642ae6a69a
-- title:
--   LFAbs: integrable w Phi
-- statement:
--   The LFAbs construction uses the integrable w Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegrandIntegrable.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegrandIntegrable.lean#L67-L80

import Mathlib
import Definitions.hex_5f.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_FComb
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
import Definitions.hex_27.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDoubleIntegralIdentity
import Definitions.hex_08.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHolomorphyInParameter
import Definitions.hex_45.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegrandIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Filter Topology
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFAbs
open Ad3 Ad3.LFS GlobalTheory.CompanionTheory.LFHolP
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.LFAbs.integrable_wPhi : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle)
    (ν : Fˣ →* ℂˣ) (W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ),
    Ad3.LFS.Hyp ψ ν W' Φ → ∀ g : GL (Fin 3) F,
    Integrable (fun h : GL (Fin 2) F =>
      W' h⁻¹ * Ad3.mp (GeneralLinearGroup.det h) (3 / 2) * Ad3.LFS.inn ψ Φ h g) (Ad3.LFS.hG ψ) := by sorry
