-- Prove2me | Theorems.hex_15.hex_f7.Thm_GlobalTheory_CompanionTheory_Equi_summable_of_close
-- name    : GlobalTheory.CompanionTheory.Equi.summable_of_close
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:21:46.47713+00:00
-- url     : https://prove2.me/theorems/15f748b3-ffa6-59fd-88c7-fd8e3bf6a7fe
-- title:
--   Equi: summable of close
-- statement:
--   The Equi construction uses the summable of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Equidistribution.lean#L37-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Equidistribution.lean#L37-L56

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_2b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCosetScaledRiemannSumStatement
import Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
import Definitions.hex_13.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCongruenceRefinementStatement
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetEmptyPlacesLatticeStatement
import Definitions.hex_c0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegralStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi

theorem GlobalTheory.CompanionTheory.Equi.summable_of_close {X γ : Type} {g : X → ℝ} (C : Finset γ) (a : γ → ℝ) (u w : γ → X → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ c ∈ C, Summable (u c)) (hw : ∀ c ∈ C, Summable (w c))
    (h : ∀ x, |g x - ∑ c ∈ C, a c * u c x| ≤ δ * ∑ c ∈ C, w c x) :
    Summable g ∧ |(∑' x, g x) - ∑ c ∈ C, a c * ∑' x, u c x| ≤ δ * ∑ c ∈ C, ∑' x, w c x := by sorry
