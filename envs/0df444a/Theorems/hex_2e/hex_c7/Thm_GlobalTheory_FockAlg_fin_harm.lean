-- Prove2me | Theorems.hex_2e.hex_c7.Thm_GlobalTheory_FockAlg_fin_harm
-- name    : GlobalTheory.FockAlg.fin_harm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:49.378129+00:00
-- url     : https://prove2.me/theorems/2ec73db5-3d08-5b56-9941-22c5aee0b8a4
-- title:
--   Fock Alg: fin harm
-- statement:
--   The Fock Alg construction uses the fin harm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean#L44-L58

import Mathlib
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable MvPolynomial
open GlobalTheory GlobalTheory.FockAlg
open FinHarm

theorem GlobalTheory.FockAlg.fin_harm : ∀ (P Q R S : ℕ) (h : Pol P Q R S), h ∈ harm2 P Q R S →
    ∃ H0 : Submodule ℂ (Pol P Q R S), FiniteDimensional ℂ H0 ∧ h ∈ H0 ∧
      (∀ v ∈ H0, v ∈ harm2 P Q R S) ∧ KStable (fockAct1 P Q R S) H0 ∧
      KStable (fockAct2 P Q R S) H0 := by sorry
