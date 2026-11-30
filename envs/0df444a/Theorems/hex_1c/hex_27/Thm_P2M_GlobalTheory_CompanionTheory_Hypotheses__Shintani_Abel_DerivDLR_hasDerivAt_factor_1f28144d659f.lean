-- Prove2me | Theorems.hex_1c.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_factor_1f28144d659f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_factor_1f28144d659f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:34.815917+00:00
-- url     : https://prove2.me/theorems/1c276466-afd0-5b79-aecf-63256bdde07f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At factor 1f28144d659f: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At factor 1f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At factor 1f28144d659f construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Deriv DLR has Deriv At factor 1f28144d659f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesRealDerivativeFormula.lean#L35-L52

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_b4.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DerivDLR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_factor_1f28144d659f (a : ι → Fin r → ℝ) (b : ι → ℝ) (w : ℂ) (j : ι) (i : Fin r)
    (x : Fin r → ℝ) (τ : ℝ)
    (hpos : 0 < linF a b j (x + τ • (Pi.single i 1 : Fin r → ℝ))) :
    HasDerivAt (fun t : ℝ => ((linF a b j (x + t • (Pi.single i 1 : Fin r → ℝ)) : ℝ) : ℂ) ^ w)
      ((a j i : ℂ) * (w * ((linF a b j (x + τ • (Pi.single i 1 : Fin r → ℝ)) : ℝ) : ℂ) ^ (w - 1))) τ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DerivDLR».«hasDerivAt_factor» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DerivDLR_hasDerivAt_factor_1f28144d659f
