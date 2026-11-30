-- Prove2me | Theorems.hex_37.hex_65.Thm_GlobalTheory_CompanionTheory_KMajSum_summable_lattice_majorant
-- name    : GlobalTheory.CompanionTheory.KMajSum.summable_lattice_majorant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:50:51.975892+00:00
-- url     : https://prove2.me/theorems/3765877e-002d-5ccb-a81c-709c3b7336be
-- title:
--   KMaj Sum: summable lattice majorant
-- statement:
--   The KMaj Sum construction uses the summable lattice majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L155-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L155-L183

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.KMajSum.summable_lattice_majorant :
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K →
      ∀ (w : InfinitePlace K) (M : ℕ), 0 < M →
        Summable (fun p : K × K × K =>
          if (∃ a : 𝓞 K, (a : K) = (M : K) * p.1) ∧ (∃ a : 𝓞 K, (a : K) = (M : K) * p.2.1) ∧
              (∃ a : 𝓞 K, (a : K) = (M : K) * p.2.2) then
            ((1 + w p.1 + w p.2.1) ^ 5 * (1 + w p.2.2) ^ 3)⁻¹ else (0 : ℝ)) := by sorry
