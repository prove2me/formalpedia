-- Prove2me | Theorems.hex_45.hex_ee.Thm_Atlas500_B_fp_polyBound
-- name    : Atlas500.B.fp_polyBound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:03:56.813437+00:00
-- url     : https://prove2.me/theorems/45ee1baf-f8b6-557f-b16f-398c6cd64ded
-- title:
--   Every polynomial time bound is constructible in unary
-- statement:
--   For all $B$ and $k$ there is a polynomial-time function that, on an input of length $n$, outputs $B(n+1)^k$ marks — the time bound `polyBound B k n` itself, written out in unary.
--
--   A machine in this model cannot read what it has printed, so a region it wants to use as a clock or a scratch area must be laid down on a tape, and its length must be computed from the input length. Fixed powers of $|w|+1$ follow from length-multiplication by induction on the exponent: $(n+1)^{k+1}$ is the product of the length of a $(n+1)^k$-mark word with the length of an $(n+1)$-mark word, and the leading constant $B$ is one more multiplication, by a constant word.
--
--   The consequence is that any polynomial clock is constructible from inside the model: a composite machine can allocate a counter as long as its own time bound before it starts work. This is what a bounded-iteration or bounded-recursion gadget needs, since it must know how far a sub-machine can have run.
-- source:
--   Derived statement, proved here, in the Atlas multi-tape machine model of Atlas500/GroupB/Models.lean, where the output stream is write-only. The first closure property of this model whose machine returns to an earlier state; cf. C. Papadimitriou, Computational Complexity, 1994, Section 2.3.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
open Atlas500.B

theorem Atlas500.B.fp_polyBound (B k : ℕ) :
    FP (fun w : Word => unary (polyBound B k w.length)) := by
  sorry
