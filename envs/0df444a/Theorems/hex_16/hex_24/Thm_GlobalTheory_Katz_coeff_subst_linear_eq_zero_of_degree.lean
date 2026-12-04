-- Prove2me | Theorems.hex_16.hex_24.Thm_GlobalTheory_Katz_coeff_subst_linear_eq_zero_of_degree
-- name    : GlobalTheory.Katz.coeff_subst_linear_eq_zero_of_degree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:55.116027+00:00
-- url     : https://prove2.me/theorems/16240a02-57c3-5942-9f02-7df69fd4bd35
-- title:
--   Katz: coeff subst linear eq zero of degree
-- statement:
--   The Katz construction uses the coeff subst linear eq zero of degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCoboundaryOneAdditiveEqZeroOfDegree.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCoboundaryOneAdditiveEqZeroOfDegree.lean#L40-L54

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_84.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCoboundaryOneAdditiveEqZeroOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.coeff_subst_linear_eq_zero_of_degree {R σ τ : Type} [CommRing R] [Finite σ]
    {a : σ → MvPowerSeries τ R} (ha : ∀ i, (a i).IsHomogeneous 1) {N : ℕ}
    {b : MvPowerSeries σ R} (hb : ∀ α : σ →₀ ℕ, α.degree = N → coeff α b = 0)
    {γ : τ →₀ ℕ} (hγ : γ.degree = N) : coeff γ (subst a b) = 0 := by sorry
