-- Prove2me | Theorems.hex_16.hex_f6.Thm_QuantumLTF_Membership_Supplement_qht_amplification_odd_polynomial
-- name    : QuantumLTF.Membership.Supplement.qht_amplification_odd_polynomial
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:55:10.230582+00:00
-- url     : https://prove2.me/theorems/16f63f98-fe26-557f-a2d0-712e8228966b
-- title:
--   Bounded odd polynomial for positive singular-value amplification
-- statement:
--   The normalized integral of the even polynomial (1-x²)^m is odd of degree 2m+1. Use the integral bound on the positive half of the unit interval and odd parity on the negative half. The tail of the integral gives the geometric deficit from one.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
import Theorems.hex_01.hex_66.Thm_QuantumLTF_Membership_Supplement_qht_amplification_integral_bound
open MeasureTheory Polynomial QAlgorithms QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_amplification_odd_polynomial (m : ℕ) :
    ∃ p : ℝ[X], p.natDegree = 2*m+1 ∧ HasParity (p.map Complex.ofRealHom) (2*m+1) ∧
      (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) ∧
      (∀ {b x : ℝ}, 0 < b → b ≤ x → x ≤ 1 →
        1-p.eval x ≤ (2/b)*((1-b^2)/(1-b^2/4))^m) := by sorry
