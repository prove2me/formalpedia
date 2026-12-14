-- Prove2me | Theorems.hex_18.hex_dc.Thm_CatalyticNC2_l1_virtual_input
-- name    : CatalyticNC2.l1_virtual_input
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:10:13.034549+00:00
-- url     : https://prove2.me/theorems/18dcb194-2f10-5576-89fc-4e5d3020d652
-- title:
--   A register program on a virtual input can be run through a reader
-- statement:
--   Let $P$ be a register program with $R$ registers and let $\mathit{Rd}$ be a program with $R+E+2$ registers. There are a program $P'$ with $R+E+2$ registers and a constant $A$, depending only on $P$ and $\mathit{Rd}$, such that the following holds for all inputs $w$ and $y$, every width $W$ with $|y|+2\le 2^W$ and every $B$ for which $\mathit{Rd}$ is a reader for $y$ on $w$ at width $W$ within $B$ steps.
--
--   If $P$ on input $y$ at width $W$ goes from a state $s$ with input head at most $|y|+1$ to a state $s'$ in $t$ steps, and $\hat s$ represents $s$, then $P'$ on input $w$ at width $W$ goes from $\hat s$ to a state that represents $s'$ in at most $A\,(B+1)\,(t+1)$ steps.
--
--   So a program written for an input that is only available through a subroutine can be run with the same registers, tape and output, at the cost of one subroutine call per step.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, paragraph "Minor edge cases and variants" ("provided gate descriptions are logspace-accessible in polynomial time")

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual

namespace CatalyticNC2

theorem l1_virtual_input (R E : ℕ) (P : CatalyticMatching.Impl.Prog R)
    (Rd : CatalyticMatching.Impl.Prog (R + (E + 2))) :
    ∃ (P' : CatalyticMatching.Impl.Prog (R + (E + 2))) (A : ℕ),
      ∀ (w y : List Bool) (W B : ℕ), y.length + 2 ≤ 2 ^ W → ReaderOK R E Rd w y W B →
        ∀ (s s' : CatalyticMatching.Impl.St R) (t : ℕ)
          (ŝ : CatalyticMatching.Impl.St (R + (E + 2))),
          VRel w W s ŝ → s.ih ≤ y.length + 1 →
          CatalyticMatching.Impl.Exec y W P s s' t →
          ∃ (ŝ' : CatalyticMatching.Impl.St (R + (E + 2))) (t' : ℕ),
            CatalyticMatching.Impl.Exec w W P' ŝ ŝ' t' ∧ VRel w W s' ŝ' ∧
            t' ≤ A * (B + 1) * (t + 1) := by sorry

end CatalyticNC2
