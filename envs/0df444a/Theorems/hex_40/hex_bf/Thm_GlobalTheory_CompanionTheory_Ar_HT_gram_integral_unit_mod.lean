-- Prove2me | Theorems.hex_40.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_HT_gram_integral_unit_mod
-- name    : GlobalTheory.CompanionTheory.Ar.HT.gram_integral_unit_mod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:08.2965+00:00
-- url     : https://prove2.me/theorems/40bfa3e9-e9ce-5bd5-aee8-31aaf5b64b65
-- title:
--   HT: gram integral unit mod
-- statement:
--   The HT construction uses the gram integral unit mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateChartDifferentGenerators.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateChartDifferentGenerators.lean#L9-L10

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_52.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDifferentGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT

theorem GlobalTheory.CompanionTheory.Ar.HT.gram_integral_unit_mod : ∀ (A K : Type) [CommRing A] [Field K] [Algebra A K] [CharZero K] (hAK : Function.Injective (algebraMap A K)) (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (σ : E →+* K) (d : A), (∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range) → GeneratesDiff σ d → ∃ G H Z Z' : Matrix (Fin N) (Fin N) A, (∀ i j, algebraMap A K (G i j) = D.gram σ d i j) ∧ G * H = 1 + ((p : A) ^ R) • Z ∧ H * G = 1 + ((p : A) ^ R) • Z' := by sorry
