-- Prove2me | Theorems.hex_41.hex_0f.Thm_APSCounting893_Main_finite_field_prime_circuit_reduction
-- name    : APSCounting893.Main.finite_field_prime_circuit_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:15:15.630649+00:00
-- url     : https://prove2.me/theorems/410f387f-c731-5896-98d0-ab15b6ff66af
-- title:
--   Finite-extension APS reduces to an actual prime-field circuit
-- statement:
--   Let p be any prime and let $E=\mathbb F_p[T]/(f)$ be the actual coefficient field presented by an irreducible polynomial f, which need not be monic. Let C be any valid division-free n-input circuit over E. Construct the explicit circuit W by lifting power-basis coefficients to an added parameter and appending the defining-polynomial and pole-control outputs. The pole-control exponent uses the internal bound
--   $$
--   D=2^N,
--   $$
--   where N is the number of gates in the shared coefficient-lift circuit.
--
--   The circuit W is valid and division-free over the prime-field presentation $Q=\mathbb F_p[T]/(T)$, and
--   $$
--   \operatorname{APS}_Q(W)\iff\operatorname{APS}_E(C).
--   $$
--   Both APS predicates use image closure over the actual algebraic closure of the indicated presented coefficient field.
--
--   There is no lower characteristic bound, separability condition on the map, expanded-degree promise, or bound on approximate input poles. The internal exponential degree bound is derived from the circuit gates. This theorem verifies the concrete reduction's semantics; the uniform polynomial-time encoding theorem is separate.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, finite coefficient fields and arbitrary-characteristic residue specialization; input circuit/formal-degree discussion, printed p. 15; Theorem 3.11, printed p. 13. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 6.7, printed p. 50 (PDF page 52), finite-extension root-parameter representation. https://arxiv.org/pdf/2602.17904. This is a derived concrete circuit implementation of the coefficient-field reduction, using the independently proved weighted pole-control equivalence. The source defining polynomial is not normalized or replaced in the target statement.

import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_field_prime_circuit_reduction
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    let Q := primeCoefficientPresentation p hp
    let W := finiteFieldAPSReductionCircuit f C
    ValidCircuit Q W ∧
      (∀ gate∈W.gates,match gate with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS Q (circuitPolynomials Q W) ↔
        PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C)) := by sorry
