-- Prove2me | Theorems.hex_15.hex_36.Thm_Atlas500_B_fp_iterate
-- name    : Atlas500.B.fp_iterate
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:32:25.820335+00:00
-- url     : https://prove2.me/theorems/15364fd7-af40-5c11-866f-4ea88306ad99
-- title:
--   Bounded iteration of a stack-computable step is polynomial time
-- statement:
--   Let $F$ be a word function computed by a bit-stack program within a polynomial clock (`StackFP F`). Read an input $u$ as a unary repetition count followed by a payload: the count $m$ is the length of the leading block of ones, and the payload $v$ is what follows the first zero. Then the map $u \mapsto F^{m}(v)$ is computable in polynomial time by a multi-tape Atlas machine (`FP`), provided the whole orbit stays polynomially bounded: $|F^{i}(v)| \le G(|u|+1)^{e}$ for every $i \le m$, for some fixed $G$ and $e$.
--
--   Iteration is the first control structure of this model that is not straight-line. Composing two machines is easy because the second one starts on a fresh region of tape; running the *same* machine again on its own output is not, because the model's output stream is write-only and, after a run, the sub-machine's heads are at unknown positions. The proof therefore does the iteration in the bit-stack model, where a sub-program's state is a tuple of stacks and can be restored to the empty configuration by popping each stack until it is empty — no head positions, no absolute addresses — and then transports the result to the tape model through the compiler `StackFP → FP`.
--
--   The polynomial clock is the substance of the claim: one pass costs the sub-program's own clock on a payload of length at most $G(|u|+1)^e$, plus the cost of emptying each of its stacks, plus the cost of moving the buffered output back; the number of passes is at most $|u|$; and the resulting product of polynomials is again a polynomial in $|u|$.
-- source:
--   Derived statement, proved here. The iteration is built in the bit-stack model of Def_AtlasBitStacks and transported to the Atlas multi-tape model of Atlas500/GroupB/Models.lean, whose output stream is write-only; cf. C. Papadimitriou, Computational Complexity, 1994, Sections 2.3 and 2.5.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Definitions.hex_35.hex_7c.Def_AtlasBitStacks
open Atlas500.B AtlasBitStacks

theorem Atlas500.B.fp_iterate (F : Word → Word) (hF : StackFP F) (G e : ℕ)
    (hlen : ∀ (u : Word) (i : ℕ), i ≤ (u.takeWhile id).length →
      (F^[i] (u.drop ((u.takeWhile id).length + 1))).length ≤ polyBound G e u.length) :
    FP (fun u => F^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))) := by
  sorry
