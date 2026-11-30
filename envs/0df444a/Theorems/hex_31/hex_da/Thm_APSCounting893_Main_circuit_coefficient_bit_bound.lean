-- Prove2me | Theorems.hex_31.hex_da.Thm_APSCounting893_Main_circuit_coefficient_bit_bound
-- name    : APSCounting893.Main.circuit_coefficient_bit_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:34:16.458197+00:00
-- url     : https://prove2.me/theorems/31dad6b2-b948-52b6-a310-63d7346d972d
-- title:
--   Uniform singly exponential coefficient bit bound for circuit integer fractions
-- statement:
--   Let $C$ be a rational arithmetic circuit, let $L$ be the length of its complete binary encoding, and let $s$ be its number of gates. If the gatewise integer numerator–denominator interpretation succeeds, then every resulting pair $(P,Q)$ and every monomial exponent $e$ satisfy
--   $$\operatorname{bitlength}(|[X^e]P|),\ \operatorname{bitlength}(|[X^e]Q|)\le(L+1)2^s+1.$$
--   Since $s\le L$, this is one singly exponential bound in the actual input length. The estimate includes the input scalar numerator and denominator lengths and is uniform over all coefficients, including absent monomials. It supplies the coefficient-packing size bound before the source reduction to integer straight-line-program bit access.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15, output coefficient bit lengths and gatewise denominator clearing; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Explicit binary bound for that statement.

import Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.circuit_coefficient_bit_bound {n : ℕ} (C : ArithmeticCircuit n)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,∀ e : Fin n →₀ ℕ,
      (p.1.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 ∧
      (p.2.coeff e).natAbs.bits.length ≤ (C.encode.length+1)*2^C.gates.length+1 := by sorry
