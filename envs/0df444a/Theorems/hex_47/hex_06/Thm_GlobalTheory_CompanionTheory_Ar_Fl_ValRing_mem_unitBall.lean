-- Prove2me | Theorems.hex_47.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ValRing_mem_unitBall
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.ValRing.mem_unitBall
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:27.80207+00:00
-- url     : https://prove2.me/theorems/47069151-3fd4-430b-8f02-51be079ad01c
-- title:
--   Val Ring: mem unit Ball
-- statement:
--   The Val Ring construction uses the mem unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/PadicEmbeddingDiscreteValuationRing.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/PadicEmbeddingDiscreteValuationRing.lean#L37-L37

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])

theorem GlobalTheory.CompanionTheory.Ar.Fl.ValRing.mem_unitBall {a : K} : a ∈ unitBall j ↔ ‖j a‖ ≤ 1 := by sorry
