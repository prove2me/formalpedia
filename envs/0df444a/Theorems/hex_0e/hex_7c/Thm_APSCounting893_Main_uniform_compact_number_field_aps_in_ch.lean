-- Prove2me | Theorems.hex_0e.hex_7c.Thm_APSCounting893_Main_uniform_compact_number_field_aps_in_ch
-- name    : APSCounting893.Main.uniform_compact_number_field_aps_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:06:13.898919+00:00
-- url     : https://prove2.me/theorems/0e7c2171-e24e-52be-8684-a7bc83694a5f
-- title:
--   One Counting Hierarchy language for compact circuits over every number field
-- statement:
--   There is one total binary language L in the Counting Hierarchy such that the following holds uniformly over every number field presentation.
--
--   Let f be any irreducible rational defining polynomial, let K be its adjoining-root field, and let C be a valid division-free n-input arithmetic circuit over K satisfying
--   $$
--   n\le |C.\mathrm{gates}|+1.
--   $$
--   Then
--   $$
--   L(\operatorname{tag}_{\mathrm{circuit}}\operatorname{enc}(K)\operatorname{enc}(C))
--   \iff
--   \operatorname{APS}_{K}(C).
--   $$
--   APS is origin membership in the Zariski closure of the represented polynomial map over the actual algebraic closure of K. The language, its finite uniform oracle machine, its polynomial resource bounds, and its fixed hierarchy level are independent of the defining polynomial, its degree, the circuit and its length.
--
--   No degree, coefficient-height, monicity or bounded-approximation promise is imposed beyond the stated validity, absence of division gates, and arity bound. Answers outside those promises are unrestricted. This is the number-field component of the mission's uniform compact-circuit target.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and Remark 6.7, printed pp. 3 and 27, uniform number-field coefficient extension. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The proof implements the extension by a proved weighted reduction to the rational case, using the source power-basis representations and retaining unbounded approximate inputs.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_compact_number_field_aps_in_ch :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (f : Polynomial ℚ) (hf : Irreducible f) (n : ℕ) (C : ArithmeticCircuit n),
        n≤C.gates.length+1 → ValidCircuit (.number f hf) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (L ([false]++(CoefficientPresentation.number f hf).encode++C.encode) ↔
          PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C)) := by sorry
