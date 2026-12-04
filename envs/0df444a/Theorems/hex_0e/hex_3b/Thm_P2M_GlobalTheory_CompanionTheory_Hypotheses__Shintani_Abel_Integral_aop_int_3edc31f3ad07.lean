-- Prove2me | Theorems.hex_0e.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_aop_int_3edc31f3ad07
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_aop_int_3edc31f3ad07
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:56:07.399571+00:00
-- url     : https://prove2.me/theorems/0e3b10aa-e6db-59a5-80c5-fc3d5179357b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral aop int 3edc31f3ad07: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral aop int 3edc31f3ad07
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral aop int 3edc31f3ad07 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Integral aop int 3edc31f3ad07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightedSumDecompositionDenominators.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightedSumDecompositionDenominators.lean#L67-L75

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_5e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBounded
import Definitions.hex_2b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceSummable
import Definitions.hex_22.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDifferentiableLeftStrip
import Definitions.hex_c6.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedSumDecompositionDenominators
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.Integral

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_aop_int_3edc31f3ad07 {l K r : ℕ} {i : Fin r} {v : (Fin r → ℕ) → ℚ} (hl : 0 < l) (h : IntW l K v) :
    IntW l (K + 1) (Aop l i v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«Integral».«aop_int» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_Integral_aop_int_3edc31f3ad07
