-- Prove2me | Theorems.hex_10.hex_c5.Thm_GlobalTheory_SteinFibre_exists_mul_eq_mul_pow_of_uniformizer
-- name    : GlobalTheory.SteinFibre.exists_mul_eq_mul_pow_of_uniformizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:06:30.574164+00:00
-- url     : https://prove2.me/theorems/10c58f0f-d2d9-412e-bf03-cafa1fd419be
-- title:
--   Stein Fibre: exists mul eq mul pow of uniformizer
-- statement:
--   The Stein Fibre construction uses the exists mul eq mul pow of uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicative.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizerOrderMultiplicative.lean#L9-L31

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.exists_mul_eq_mul_pow_of_uniformizer {A : Type} [CommRing A] [IsDedekindDomain A]
    (P : Ideal A) [P.IsPrime] (π a : A) (n : ℕ) (hπ : π ∈ P) (hπ2 : π ∉ P ^ 2)
    (ha : a ∈ P ^ n) (ha1 : a ∉ P ^ (n + 1)) :
    ∃ s s' : A, s ∉ P ∧ s' ∉ P ∧ s' * a = s * π ^ n := by sorry
