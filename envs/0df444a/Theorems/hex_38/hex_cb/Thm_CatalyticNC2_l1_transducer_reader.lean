-- Prove2me | Theorems.hex_38.hex_cb.Thm_CatalyticNC2_l1_transducer_reader
-- name    : CatalyticNC2.l1_transducer_reader
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:10:36.597819+00:00
-- url     : https://prove2.me/theorems/38cb4181-c561-5bfa-94d3-a54014252bf5
-- title:
--   A logspace transducer yields a reader for its output
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   Let $U$ be a machine, $k$ a constant and $R$ a number of registers. There are a number $E$ of extra registers, constants $c$ and $q$, and a register program $\mathit{Rd}$ with $R+E+2$ registers such that the following holds. Let $w$ and $y$ be bit strings such that $U$ on input $w$, with an empty catalytic tape, halts within $(|w|+2)^k$ steps with output $y$ and work head on the first $k\,\ell(|w|)$ cells. Then for every width $W\ge c\,\ell(|w|)$, the program $\mathit{Rd}$ is a reader for $y$ on the real input $w$ at width $W$ within $(|w|+2)^q$ steps.
--
--   So each symbol of the output of a logspace transducer can be recomputed on demand by a register program with registers of logarithmic width, in polynomial time, without touching the catalytic tape.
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

theorem l1_transducer_reader (U : CatalyticMatching.General.Machine) (k R : ℕ) :
    ∃ (E c q : ℕ) (Rd : CatalyticMatching.Impl.Prog (R + (E + 2))),
      ∀ (w y : List Bool),
        Evaluates U w [] y (k * CatalyticMatching.General.logBudget w.length)
          ((w.length + 2) ^ k) →
        ∀ W : ℕ, c * CatalyticMatching.General.logBudget w.length ≤ W →
          ReaderOK R E Rd w y W ((w.length + 2) ^ q) := by sorry

end CatalyticNC2
