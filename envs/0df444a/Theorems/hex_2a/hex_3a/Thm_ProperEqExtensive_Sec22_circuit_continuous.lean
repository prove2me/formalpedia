-- Prove2me | Theorems.hex_2a.hex_3a.Thm_ProperEqExtensive_Sec22_circuit_continuous
-- name    : ProperEqExtensive.Sec22.circuit_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:07:05.471209+00:00
-- url     : https://prove2.me/theorems/2a3af9e1-4ef0-59df-88e0-c92f89e4aeff
-- title:
--   Arithmetic circuits compute continuous functions
-- statement:
--   Every arithmetic circuit computes a continuous function.
--
--   An arithmetic circuit is a straight-line program whose gates are input variables, rational constants, or one of $+,-,\times,\max,\min$ applied to two earlier gates. Let $C$ be such a circuit, and read $p$ of its gates as outputs. Then the induced map
--
--   $$
--   F_C:\mathbb R^n\to\mathbb R^p,\qquad x\mapsto (\text{values of the output gates of } C \text{ on input } x)
--   $$
--
--   is continuous.
--
--   This is the remark in Section 2.2 of the source: "Such a circuit, by construction, always encodes a continuous function." It is what makes the fixed-point problems defining $\mathsf{FIXP}_a$, PPAD and CLS (Definitions 2.7-2.8) well posed: Brouwer's theorem applies to every circuit mapping the cube $[0,1]^n$ into itself.
--
--   **Formalization Note** The circuit is `Circuit` from the platform definition `ProperEqExtensive_Circuit`, with the map `C.toFun p`. Out-of-range input indices, gate references and outputs evaluate to the constant $0$, so the statement needs no well-formedness hypothesis.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8), first paragraph: 'Such a circuit, by construction, always encodes a continuous function.'

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem circuit_continuous (C : Circuit) (n p : ℕ) :
    Continuous (fun x : Fin n → ℝ => C.toFun p x) := by sorry

end ProperEqExtensive.Sec22
