-- Prove2me | Theorems.hex_46.hex_ad.Thm_APSCounting893_Main_uniform_division_removal_circuit_encoding
-- name    : APSCounting893.Main.uniform_division_removal_circuit_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:11:19.151751+00:00
-- url     : https://prove2.me/theorems/46ad8bfa-db7c-5707-9896-5130dc28a2d1
-- title:
--   Uniform native encoding of the exact division-removal circuit
-- statement:
--   There is one total ordinary polynomial-time function on binary words that emits exactly the prescribed division-removal circuit encoding:
--   $$
--   f(0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(C))
--   =
--   0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(D_C).
--   $$
--   Here $P$ is any supported coefficient presentation, $C$ is any typed arithmetic circuit with sharing and possible division gates, and $D_C$ is the explicit published common-denominator division-removal constructor in one extra variable. The field presentation is copied verbatim. The function invokes no field-validity, arithmetic, polynomial-identity or APS oracle, and is total on malformed words with arbitrary answers there.
--
--   The exact encoding identity does not require the circuit's semantic validity; those promises are used separately to prove validity and APS equivalence of the constructed circuit. The machine and polynomial bound are uniform over all field presentations, arities and circuit sizes.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3, proof of Theorem 1.3, printed pp. 26–27, and Remarks 1.6 and 6.7 (field representations). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_division_removal_circuit_encoding :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n : ℕ) (C : ArithmeticCircuit n),
        f ([false] ++ P.encode ++ C.encode)=
          [false] ++ P.encode ++ (divisionRemovedCircuit C).encode := by sorry
