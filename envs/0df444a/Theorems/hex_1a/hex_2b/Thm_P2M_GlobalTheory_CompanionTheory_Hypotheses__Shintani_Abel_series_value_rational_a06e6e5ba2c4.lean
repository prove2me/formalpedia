-- Prove2me | Theorems.hex_1a.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_series_value_rational_a06e6e5ba2c4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_series_value_rational_a06e6e5ba2c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:42.848983+00:00
-- url     : https://prove2.me/theorems/1a2b44a0-9572-5a0e-bc21-e660409e4028
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel series value rational a06e6e5ba2c4: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel series value rational a06e6e5ba2c4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel series value rational a06e6e5ba2c4 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel series value rational a06e6e5ba2c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationDecompositionFiniteDifferences.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationDecompositionFiniteDifferences.lean#L11-L34

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_74.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeValuesNegativeIntegerRationalStatement
import Definitions.hex_a8.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeTilingBySignRegionsStatement
import Definitions.hex_df.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationDecompositionFiniteDifferences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_series_value_rational_a06e6e5ba2c4 : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (u : (Fin r → ℕ) → ℚ) (cs : List (Fin r)) (N p : ℕ), Fintype.card ι * p < N →
  (∀ i, cs.count i = N ∨ ∀ m, m i ≠ 0 → u m = 0) →
  (∀ m : Fin r → ℕ, ∃ q : ℚ, ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p = (q : ℝ)) →
  ∃ q : ℚ, ∑' m, (u m : ℂ) * DL cs (coneTerm a b (-(p : ℂ))) m = (q : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«series_value_rational» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_series_value_rational_a06e6e5ba2c4
