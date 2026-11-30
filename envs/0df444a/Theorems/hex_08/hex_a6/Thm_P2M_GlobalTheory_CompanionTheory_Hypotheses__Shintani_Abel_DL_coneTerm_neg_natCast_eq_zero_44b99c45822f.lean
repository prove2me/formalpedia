-- Prove2me | Theorems.hex_08.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_neg_natCast_eq_zero_44b99c45822f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_neg_natCast_eq_zero_44b99c45822f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:06.086011+00:00
-- url     : https://prove2.me/theorems/08a656df-2151-59c8-9261-ada79a2d8465
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term neg nat Cast eq zero 44b99c45822f: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term neg nat Cast eq
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term neg nat Cast eq zero 44b99c45822f construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel DL cone Term neg nat Cast eq zero 44b99c45822f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeValuesNegativeIntegerRational.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeValuesNegativeIntegerRational.lean#L128-L133

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_d9.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeValuesNegativeIntegerRational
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_neg_natCast_eq_zero_44b99c45822f : ∀ (ι : Type) [Fintype ι] (r : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ) (cs : List (Fin r)) (i : Fin r) (N p : ℕ), cs.count i = N → Fintype.card ι * p < N →
  ∀ m, DL cs (coneTerm a b (-(p : ℂ))) m = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DL_coneTerm_neg_natCast_eq_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DL_coneTerm_neg_natCast_eq_zero_44b99c45822f
