-- Prove2me | Theorems.hex_1a.hex_d2.Thm_AMRangeAvoid_Characterization_Aux_circuitEval_polyTime
-- name    : AMRangeAvoid.Characterization.Aux.circuitEval_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:47.453441+00:00
-- url     : https://prove2.me/theorems/1ad2b645-215d-411d-aeab-b0ea42f25047
-- title:
--   Circuit evaluation is computable in polynomial time
-- statement:
--   The circuit value problem for the mission's explicit circuit descriptions is solvable in deterministic polynomial time. Precisely, the map that sends the tuple encoding $\langle c,u\rangle$ of a circuit description $c$ and an input string $u$ to the output string $D(u)$ of the circuit $D$ described by $c$ (and to the empty string when $c$ is not a valid description, or when the input is not a pair) is computable in polynomial time.
--
--   Circuits are given as topologically ordered lists of constant, input, NOT, AND and OR gates with explicit output wires; evaluation computes each gate once, in order.
--
--   **Formalization Note** Polynomial time is `PolyTime` (Mathlib `TM2`); `decodeCircuit` rejects invalid codes, forward references and trailing bits.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, Definition 2.7 and Definition 3.1, printed pp.10, 14 (PDF pp.12, 16): circuits given by explicit descriptions

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem circuitEval_polyTime : PolyTime (fun b => match readFrames 2 b with
    | some ([c, u], []) => match decodeCircuit c with
      | some C => C.eval u
      | none => []
    | _ => []) := by sorry

end AMRangeAvoid.Characterization.Aux
