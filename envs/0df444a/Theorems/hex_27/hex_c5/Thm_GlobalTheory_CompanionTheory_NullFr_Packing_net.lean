-- Prove2me | Theorems.hex_27.hex_c5.Thm_GlobalTheory_CompanionTheory_NullFr_Packing_net
-- name    : GlobalTheory.CompanionTheory.NullFr.Packing.net
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:33.950102+00:00
-- url     : https://prove2.me/theorems/27c5791a-598c-5780-9b11-c97c42c7d66d
-- title:
--   Packing: net
-- statement:
--   The Packing construction uses the net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureUnitImage.lean#L75-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasureUnitImage.lean#L75-L171

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_63.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureUnitImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.Packing

theorem GlobalTheory.CompanionTheory.NullFr.Packing.net : ∀ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] (md : Aˣ →* ℝ≥0) (_ : IsHaarMod md) (f : A) (_ : f * f = f) (C U : Set A) (_ : IsCompact C) (_ : U ∈ 𝓝 (0 : A)),
    ∃ (κ : ℝ≥0) (V : Set A), V ∈ 𝓝 (0 : A) ∧ ∀ u : Aˣ, (1 - f) * (u : A) = 1 - f → f * (u : A) ∈ V →
      ∃ N : Finset A, (∀ p ∈ N, f * p = p ∧ p ∈ C) ∧ (N.card : ℝ≥0) * md u ≤ κ ∧
        ∀ c ∈ C, f * c = c → ∃ p ∈ N, ∃ w ∈ U, f * w = w ∧ c = p + u * w := by sorry
