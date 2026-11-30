-- Prove2me | Theorems.hex_23.hex_c3.Thm_AMRangeAvoid_Characterization_Aux_polyTime_pair
-- name    : AMRangeAvoid.Characterization.Aux.polyTime_pair
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:38.20269+00:00
-- url     : https://prove2.me/theorems/23c30028-a974-5f04-96ec-6c7f8f78d214
-- title:
--   Polynomial-time maps can be paired
-- statement:
--   If $a,b:\{0,1\}^*\to\{0,1\}^*$ are computable in polynomial time, then so is the map
--
--   $$x\longmapsto \langle a(x),b(x)\rangle,$$
--
--   where $\langle u,v\rangle$ is the mission's self-delimiting tuple encoding (each component is preceded by its length in unary and a separator).
--
--   Together with closure under composition, this lets an algorithm run several polynomial-time subroutines on the same input and combine their outputs, which is how all reductions of §3 are assembled.
--
--   **Formalization Note** Polynomial time is `PolyTime`: an actual Mathlib `TM2` machine with a polynomial clock, on strings encoded as themselves; the tuple encoding is `tupleCode`.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, §2 preamble, printed p.9 (PDF p.11): closure of deterministic polynomial time used throughout §3

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem polyTime_pair {a b : Bits → Bits} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (fun x => tupleCode [a x, b x]) := by sorry

end AMRangeAvoid.Characterization.Aux
