-- Prove2me | Theorems.hex_46.hex_81.Thm_BB5_S4_halt_le_0RB
-- name    : BB5.S4_halt_le_0RB
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-09T16:33:53.212287+00:00
-- url     : https://prove2.me/theorems/4681ded4-29cd-5710-88db-097cf8c0bc6b
-- title:
--   4-state TNF branch $0RB$: halts within 107 steps or never
-- statement:
--   Let $M$ be a 4-state, 2-symbol Turing machine started on the all-zero tape in state $A$. Suppose its transition $\delta(A,0)$ writes $0$, moves the head **right**, and enters state $B$ (the Tree Normal Form case $0RB$). Then either $M$ never halts, or it halts in at most $107$ steps, counting the final halting transition.
--
--   This is one of the two halting-capable branches of the $S(4) \le 107$ upper bound. Machines whose first transition goes to $C$ or $D$ reduce to it by renaming states, and machines whose first transition goes left reduce to it by reflecting the tape.
-- source:
--   The bbchallenge Collaboration, Determination of the fifth Busy Beaver value, arXiv:2509.12337, Theorem 6.3 (S(4) = 107; confirms A. Brady, Math. Comp. 40 (1983)); Coq-BB5 https://github.com/ccz181078/Coq-BB5

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver

namespace BB5

theorem S4_halt_le_0RB (M : FCP.BusyBeaver.TM 4)
    (hA0 : M.trans ⟨0, by omega⟩ false = (false, true, some ⟨1, by omega⟩)) :
    (∀ t : ℕ, FCP.BusyBeaver.run M (FCP.BusyBeaver.init (by omega)) t ≠ none) ∨
      (∃ t : ℕ, t ≤ 107 ∧
        FCP.BusyBeaver.HaltsIn M (FCP.BusyBeaver.init (by omega)) t) := by
  sorry

end BB5
