-- Prove2me | Theorems.hex_2a.hex_09.Thm_GL2QFT_Circuits_cyclicProcessor_action_size
-- name    : GL2QFT.Circuits.cyclicProcessor_action_size
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T07:08:30.303926+00:00
-- url     : https://prove2.me/theorems/2a0900c1-07cb-54ca-a02d-bf018b7009fb
-- title:
--   Basis action and gate count of reversible clock arithmetic
-- statement:
--   For each of the two clock-controlled translations, prove the exact basis action, including clean workspace, and bound the instruction count polynomially in the clock width and residue width.
-- source:
--   A. Kitaev, Quantum measurements and the Abelian Stabilizer Problem, arXiv:quant-ph/9511026. Reversible arithmetic compiler adapted from dmitry’s accepted Prove2Me proofs of qftModN_post_arith_poly and qftModN_roundDiv_c6_poly.

import Definitions.hex_98.hex_8d.Def_GL2QFT_Circuits_CyclicProcessor
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity

theorem GL2QFT.Circuits.cyclicProcessor_action_size (hi : Bool) (w t N : ℕ) [NeZero N] (hn : N≤2^w) :
    (ClockArith.circuit hi w t N).length≤1000000*(w+t+1000000+1)^1000000 ∧
    ∀ a b : ZMod N,∀ j : ZMod (order t),
      let a' := a-(if hi then (j.val:ZMod N) else CyclicFrequency.readout N (order t) j)
      act (circUnitary (ClockArith.circuit hi w t N)) (ket (word w t N (if hi then b else a) (if hi then a else b) j))=
        ket (word w t N (if hi then b else a') (if hi then a' else b) j) := by sorry
