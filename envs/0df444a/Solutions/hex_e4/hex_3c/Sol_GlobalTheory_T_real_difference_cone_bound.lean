-- Prove2me | solution 1 for GlobalTheory.T.real_difference_cone_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:40.171711+00:00
-- url     : https://prove2.me/submissions/b88a5816-08e1-4ca9-b4a6-969044173aa6

import Mathlib
import Definitions.hex_cd.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRational
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_0b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBoundStatement
import Definitions.hex_c3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormulaStatement
import Definitions.hex_05.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRationalStatement
import Theorems.hex_aa.hex_60.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_diff_bound_045e7f4082c8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ), (∀ j i, 0 < a j i) → (∀ j, 0 < b j) → ∀ (B R : ℕ) (cs : List (Fin r)) (β : ι → ℕ),
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖s‖ ≤ R → -(B : ℝ) ≤ s.re → ∀ x : Fin r → ℝ, (∀ i, 0 ≤ x i) →
    ‖DLR cs (Fr a b s β) x‖ ≤ C * sizeE x ^ ((Fintype.card ι : ℤ) * (B : ℤ) - ∑ j, (β j : ℤ) - (cs.length : ℤ)) := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay.diff_bound | exact GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay.diff_bound | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay.diff_bound <;> assumption)
end _root_.GlobalTheory.T
