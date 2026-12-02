-- Prove2me | Theorems.hex_37.hex_40.Thm_APSCounting893_Main_uniform_compact_finite_field_aps_in_ch
-- name    : APSCounting893.Main.uniform_compact_finite_field_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:09:42.22347+00:00
-- url     : https://prove2.me/theorems/3740cd35-22a9-5b46-a1e0-db0a59655630
-- title:
--   One Counting Hierarchy language for compact circuits over every presented finite field
-- statement:
--   There is one total binary language L in the Counting Hierarchy satisfying the following uniform finite-field APS guarantee.
--
--   Let p be any prime, given in binary, let f be any irreducible polynomial over the prime field, and let K be the finite field presented by adjoining a root of f. For every valid division-free n-input circuit C over K with
--   $$
--   n\le |C.\mathrm{gates}|+1,
--   $$
--   one has
--   $$
--   L(\operatorname{tag}_{\mathrm{circuit}}\operatorname{enc}(K)\operatorname{enc}(C))
--   \iff
--   \operatorname{APS}_{K}(C).
--   $$
--   APS uses the actual Zariski image closure over the algebraic closure of K. The one total language, finite uniform machine, polynomial resource bounds and fixed hierarchy level are independent of p, the extension degree, the circuit and its length. Answers outside the input promises are unrestricted.
--
--   No lower characteristic bound, separability assumption on the represented polynomial map, polynomial-degree promise, or bounded approximation domain is imposed. This is the finite-field component of Remark 6.7 and the remaining compact extension-field target.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and Remark 6.7, printed pp. 3 and 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Remark 6.7 specifies generic-fiber dimension, extended valuation on an algebraic closure of a Laurent-series field with residue specialization, finite extension sampling, and finite-field resultant coefficient tests through AGS26 Theorem 6.7. The compact-arity restriction is the already established preprocessing interface; it does not restrict characteristic or expanded degree.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_compact_finite_field_aps_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (.finite p hp f hf) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L ([false]++(CoefficientPresentation.finite p hp f hf).encode++C.encode) ↔
          PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C)) := by sorry
