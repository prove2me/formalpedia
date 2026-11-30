-- Prove2me | Theorems.hex_0a.hex_ec.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_linF_comparable_sizeE_5668289d7bef
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_linF_comparable_sizeE_5668289d7bef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:42.333806+00:00
-- url     : https://prove2.me/theorems/0aec3b35-9a13-54ba-bbcf-2c76a5ccc979
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel lin F comparable size E 5668289d7bef: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel lin F comparable size E 5668289d7bef
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel lin F comparable size E 5668289d7bef construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel lin F comparable size E 5668289d7bef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDerivativeGrowthBound.lean#L19-L39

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_linF_comparable_sizeE_5668289d7bef {ι : Type} {r : ℕ} (a : ι → Fin r → ℝ) (b : ι → ℝ) (j : ι)
    (ha : ∀ i, 0 < a j i) (hb : 0 < b j) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Fin r → ℝ, (∀ i, 0 ≤ x i) →
      c * sizeE x ≤ linF a b j x ∧ linF a b j x ≤ C * sizeE x := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«linF_comparable_sizeE» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_linF_comparable_sizeE_5668289d7bef
