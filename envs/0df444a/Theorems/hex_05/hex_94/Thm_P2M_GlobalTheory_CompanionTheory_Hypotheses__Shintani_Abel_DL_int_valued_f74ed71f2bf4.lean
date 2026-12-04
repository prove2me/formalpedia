-- Prove2me | Theorems.hex_05.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_int_valued_f74ed71f2bf4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_int_valued_f74ed71f2bf4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:55:57.601865+00:00
-- url     : https://prove2.me/theorems/0594118e-9c02-5e02-a6da-a5cbc79c328e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL int valued f74ed71f2bf4: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL int valued f74ed71f2bf4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL int valued f74ed71f2bf4 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL int valued f74ed71f2bf4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L14-L26

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_f1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeSeriesSpecialValueRational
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_int_valued_f74ed71f2bf4 {r : ℕ} (g : (Fin r → ℕ) → ℂ) (hg : ∀ m, ∃ z : ℤ, g m = (z : ℂ))
    (cs : List (Fin r)) : ∀ m, ∃ z : ℤ, DL cs g m = (z : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DL_int_valued» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_int_valued_f74ed71f2bf4
