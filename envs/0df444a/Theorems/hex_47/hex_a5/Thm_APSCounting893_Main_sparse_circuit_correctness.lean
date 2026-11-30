-- Prove2me | Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
-- name    : APSCounting893.Main.sparse_circuit_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:40:55.102404+00:00
-- url     : https://prove2.me/theorems/47a5c09c-90d1-5d53-864b-3db7c5e74009
-- title:
--   The constructed sparse circuit is valid and represents exactly the input polynomials
-- statement:
--   For every supported coefficient presentation $P$ and every valid sparse system $S$ in $n$ variables, let $C$ be the explicit shared-DAG construction from the sparse circuit builder. Then $C$ is a valid division-free arithmetic circuit over the same field, with the same number and order of outputs. Its represented output polynomials agree exactly with the sparse polynomials, and consequently
--   $$
--   \operatorname{APS}(C)\iff\operatorname{APS}(S).
--   $$
--   The represented polynomials are determined by the specified fraction-field circuit semantics. APS is taken over the actual algebraic closure of the constructed coefficient field. The statement applies to the rationals, number fields and finite fields with no characteristic restriction.
--
--   The construction includes empty systems, empty output polynomials, zero coefficients, zero exponents and zero input arity. This is the algebraic correctness part of the sparse-to-circuit conversion in the proof of Theorem 1.3.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6 and proof of Theorem 1.3 (sparse input by repeated squaring), printed pp. 3 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sparse_circuit_correctness {n : ℕ}
    (P : CoefficientPresentation) (S : SparseSystem n) (hS : validSparse P S) :
    let C := sparseToArithmeticCircuit S
    ValidCircuit P C ∧
      (∀ g∈C.gates, match g with | .div _ _ => False | _ => True) ∧
      (PolynomialAPS P (circuitPolynomials P C) ↔ PolynomialAPS P (sparsePolynomials P S)) ∧
      ∃ hCount : C.outputs.length=S.length,
        ∀ j : Fin S.length,
          circuitPolynomials P C (Fin.cast hCount.symm j)=sparsePolynomials P S j := by sorry
