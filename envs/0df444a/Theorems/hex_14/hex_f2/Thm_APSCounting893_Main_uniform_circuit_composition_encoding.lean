-- Prove2me | Theorems.hex_14.hex_f2.Thm_APSCounting893_Main_uniform_circuit_composition_encoding
-- name    : APSCounting893.Main.uniform_circuit_composition_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:26:44.49124+00:00
-- url     : https://prove2.me/theorems/14f2c699-4c4e-5341-90ed-9e3d13c4aa49
-- title:
--   Uniform native encoding of shared-DAG circuit composition
-- statement:
--   There is one total ordinary polynomial-time word function that computes the exact published shared-DAG composition constructor:
--   $$
--   f(\langle 0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(C),
--   0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(B)\rangle)
--   =
--   0\Vert\operatorname{encode}(P)\Vert\operatorname{encode}(C\circ B).
--   $$
--   Here $P$ is any supported coefficient presentation and $C,B$ are any typed arithmetic circuits, with arbitrary sharing and division gates. The bracket is the fixed length-delimited word-pair encoding. No validity or output-count hypothesis is needed for this encoding identity. Those hypotheses are imposed separately by the semantic composition theorem.
--
--   The function preserves the field prefix, copies constants and emits shifted wire references and variable aliases without expanding any polynomial. It is total on malformed words, with arbitrary defaults there. The machine and polynomial bound are uniform in both circuits, their arities and the coefficient presentation.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and its proof, printed pp. 3 and 26–27; preliminary variable-label normalization for the ordinary binary circuit model and the input reduction of Proposition 3.14. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.uniform_circuit_composition_encoding :
    ∃ f : Word → Word,
      Turing.MultiTapeTM.ComputableTidilyInPolyTime f
        Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits ∧
      ∀ (P : CoefficientPresentation) (n r : ℕ)
        (C : ArithmeticCircuit n) (B : ArithmeticCircuit r),
        f (pairWord ([false]++P.encode++C.encode) ([false]++P.encode++B.encode))=
          [false]++P.encode++(composeCircuit C B).encode := by sorry
