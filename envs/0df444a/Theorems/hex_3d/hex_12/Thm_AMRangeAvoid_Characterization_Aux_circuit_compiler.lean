-- Prove2me | Theorems.hex_3d.hex_12.Thm_AMRangeAvoid_Characterization_Aux_circuit_compiler
-- name    : AMRangeAvoid.Characterization.Aux.circuit_compiler
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:14:48.362502+00:00
-- url     : https://prove2.me/theorems/3d1239fd-889d-4ac2-bad8-e99229c919f7
-- title:
--   Polynomial-time computations compile uniformly into circuits
-- statement:
--   Let $h:\{0,1\}^*\to\{0,1\}^*$ be computable in polynomial time. Then there is a polynomial-time map $F$ with the following property. For every string $s$ and all $n,o\in\mathbb N$, the string $F(\langle s,1^n,1^o\rangle)$ is the description of a well-formed circuit $D$ with $n$ inputs and $o$ outputs such that, for every $z\in\{0,1\}^n$,
--
--   $$D(z)_i = h(\langle s,z\rangle)_i\qquad (0\le i<o),$$
--
--   where missing output bits of $h$ are read as $0$.
--
--   This is the standard tableau construction (Cook–Levin): a polynomial-time machine running on inputs of a fixed length is simulated by a polynomial-size circuit, and the circuit can be written down uniformly in polynomial time. It is used in Theorem 3.7 to turn the verifier and the hitting-string translator into the membership circuit of an SSLB instance.
--
--   **Formalization Note** $\langle\cdot,\cdot\rangle$ is `tupleCode`; polynomial time is `PolyTime` (Mathlib `TM2`) on both sides; circuit outputs are listed as `List.ofFn` over the first $o$ positions with `getD false`.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, proof of Theorem 3.7, printed p.18 (PDF p.20): 'The predicate P for deciding membership in T_x follows by the above definition'

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem circuit_compiler (h : Bits → Bits) (hh : PolyTime h) :
    ∃ F : Bits → Bits, PolyTime F ∧ ∀ (s : Bits) (n ol : ℕ), ∃ C : Circuit,
      F (tupleCode [s, List.replicate n true, List.replicate ol true]) = C.code ∧
      C.valid = true ∧ C.inputs = n ∧ C.outputs.length = ol ∧
      ∀ z : Word n, C.eval (wordBits z) =
        List.ofFn (fun i : Fin ol => (h (tupleCode [s, wordBits z])).getD i false) := by sorry

end AMRangeAvoid.Characterization.Aux
