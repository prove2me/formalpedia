-- Prove2me | Theorems.hex_04.hex_42.Thm_GlobalTheory_CompanionTheory_WeilSiegel_SphereCover_exists_uniformizer
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.SphereCover.exists_uniformizer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:59:20.366673+00:00
-- url     : https://prove2.me/theorems/044213e3-a0ea-5e8c-ad42-13dd2a407fd2
-- title:
--   Sphere Cover: exists uniformizer
-- statement:
--   The Sphere Cover construction uses the exists uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCompactCoverByUnitScalings.lean#L140-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCompactCoverByUnitScalings.lean#L140-L165

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_2a.hex_d2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DictionaryStatement
import Definitions.hex_c3.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCompactCoverByUnitScalings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.SphereCover

theorem GlobalTheory.CompanionTheory.WeilSiegel.SphereCover.exists_uniformizer {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π : Fv F v, π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ a : Fv F v, a ≠ 0 → ∃ j : ℤ, ‖a‖ = ‖π‖ ^ j := by sorry
