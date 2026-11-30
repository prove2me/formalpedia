-- Prove2me | solution 1 for GlobalTheory.OscExpDeriv.coeff_pow_eq_zero_of_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:12:20.695138+00:00
-- url     : https://prove2.me/submissions/5321b4ec-028d-4be7-a9f7-02cc85ba85e2

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffPowEqZeroOfDegreeLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscExpDeriv
namespace GlobalTheory.OscExpDeriv
theorem _root_.solution {σ : Type} [DecidableEq σ] (q : MvPolynomial σ ℂ)
    (hq : MvPolynomial.coeff 0 q = 0) (n : ℕ) :
    ∀ γ : σ →₀ ℕ, γ.degree < n → MvPolynomial.coeff γ (q ^ n) = 0 := by
  induction n with
  | zero => intro γ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro γ h
    rw [pow_succ, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases h2 : x.2 = 0
    · rw [h2, hq, mul_zero]
    · have hd : x.2.degree ≠ 0 := fun h0 => h2 ((Finsupp.degree_eq_zero_iff _).1 h0)
      have hs : x.1.degree + x.2.degree = γ.degree := by rw [← hx', map_add]
      rw [ih x.1 (by omega), zero_mul]
end GlobalTheory.OscExpDeriv
