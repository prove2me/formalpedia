-- Prove2me | Theorems.hex_3d.hex_df.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_norm_factor_le_352d1a2d9c49
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_norm_factor_le_352d1a2d9c49
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:37.546116+00:00
-- url     : https://prove2.me/theorems/3ddf3af4-483e-507c-b9fc-f9c65494f986
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel norm factor le 352d1a2d9c49: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel norm factor le 352d1a2d9c49
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel norm factor le 352d1a2d9c49 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel norm factor le 352d1a2d9c49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L84-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L84-L105

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_77.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_norm_factor_le_352d1a2d9c49 {ι : Type} (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (j : ι)
    (ha : ∀ i, 0 < a j i) (hb : 0 < b j) (B R β : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ ≤ R → -(B : ℝ) ≤ s.re → ∀ x : Fin r → ℝ, (∀ i, 0 ≤ x i) →
      ‖((linF a b j x : ℝ) : ℂ) ^ (-s - (β : ℂ))‖ ≤ K * sizeE x ^ ((B : ℤ) - (β : ℤ)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«norm_factor_le» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_norm_factor_le_352d1a2d9c49
