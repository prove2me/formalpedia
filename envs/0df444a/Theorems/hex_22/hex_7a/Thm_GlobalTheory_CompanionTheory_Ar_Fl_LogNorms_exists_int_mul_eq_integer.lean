-- Prove2me | Theorems.hex_22.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LogNorms_exists_int_mul_eq_integer
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.exists_int_mul_eq_integer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:25.532253+00:00
-- url     : https://prove2.me/theorems/227a6e27-46b8-4cc0-9220-6e7b32fb66e4
-- title:
--   Log Norms: exists int mul eq integer
-- statement:
--   The Log Norms construction uses the exists int mul eq integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogNormsOfNonzeroAdelic.lean#L19-L22

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9d.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogNormsOfNonzeroAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.LogNorms

theorem GlobalTheory.CompanionTheory.Ar.Fl.LogNorms.exists_int_mul_eq_integer {k : Type} [Field k] [NumberField k] (x : k) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ a : 𝓞 k, (a : k) = n * x := by sorry
