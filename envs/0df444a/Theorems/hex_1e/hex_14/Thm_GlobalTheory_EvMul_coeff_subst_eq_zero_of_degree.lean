-- Prove2me | Theorems.hex_1e.hex_14.Thm_GlobalTheory_EvMul_coeff_subst_eq_zero_of_degree
-- name    : GlobalTheory.EvMul.coeff_subst_eq_zero_of_degree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:41:33.277663+00:00
-- url     : https://prove2.me/theorems/1e144748-2756-563e-b9ac-3451189d2a24
-- title:
--   Ev Mul: coeff subst eq zero of degree
-- statement:
--   The Ev Mul construction uses the coeff subst eq zero of degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegree.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstEqZeroOfDegree.lean#L13-L27

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_17.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousMvPowerSeriesAlgHomExtStatement
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegree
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
open MvPowerSeries TensorProduct GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.EvMul

theorem GlobalTheory.EvMul.coeff_subst_eq_zero_of_degree {R : Type} [CommRing R] {σ τ : Type} [Finite σ]
    {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0) {N : ℕ}
    {f : MvPowerSeries σ R} (hf : ∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0)
    (β : τ →₀ ℕ) (hβ : β.degree < N) : coeff β (subst a f) = 0 := by sorry
