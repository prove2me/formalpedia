-- Prove2me | Theorems.hex_0d.hex_d8.Thm_GlobalTheory_summable_absNorm_rpow_heightOneSpectrum
-- name    : GlobalTheory.summable_absNorm_rpow_heightOneSpectrum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:36.072017+00:00
-- url     : https://prove2.me/theorems/0dd81dbe-6d86-4048-89a2-59530b585011
-- title:
--   Global Theory: summable abs Norm rpow height One Spectrum
-- statement:
--   The Global Theory construction uses the summable abs Norm rpow height One Spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableAbsNormRpowHeightOneSpectrum.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SummableAbsNormRpowHeightOneSpectrum.lean#L9-L13

import Mathlib
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.summable_absNorm_rpow_heightOneSpectrum :
    ∀ (F : Type) [Field F] [NumberField F] (σ : ℝ), 1 < σ →
      Summable (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) =>
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)) := by sorry
