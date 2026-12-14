-- Prove2me | Theorems.hex_18.hex_93.Thm_CatalyticNC2_l1_uniform_program
-- name    : CatalyticNC2.l1_uniform_program
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:10:59.386864+00:00
-- url     : https://prove2.me/theorems/18931a76-9e6e-50b9-912c-41952bd6ce62
-- title:
--   A register program evaluating the circuit printed by a logspace transducer
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   Let $U$ be a machine and $k$ a constant. There are a register program $P$ and constants $c,e,q$ such that the following holds. Let $w$ be an input and $I$ a valid circuit-evaluation instance with depth bound $D$ such that $U$ on input $w$, with an empty catalytic tape, halts within $(|w|+2)^k$ steps with output the encoding of $I$ and work head on the first $k\,\ell(|w|)$ cells. Put
--
--   $$b=\ell(|w|),\qquad L=\lceil D/b\rceil .$$
--
--   Then for every width $W\ge c\,(b+L\lfloor\log_2(b+2)\rfloor)$ and every catalytic tape $\tau$ of length at least $(L+1)(|w|+2)^e$, the program $P$ on the real input $w$ at width $W$, started in its initial state with tape $\tau$, halts within
--
--   $$(|w|+2)^q\,2^{\,q\,L\lfloor\log_2(b+2)\rfloor}$$
--
--   steps with the catalytic tape equal to $\tau$ and output exactly the value of $I$.
--
--   This is the depth and space tradeoff of Theorem 1 with slab depth $b=\ell(|w|)$, for a circuit that is not on the input tape but is printed by a logspace transducer.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, Theorem 2 ("For explicit (or logspace-uniform) polynomial-size, fan-in-2 Boolean circuits") and the paragraph "Minor edge cases and variants" ("The same bounds hold for logspace-uniform families of polynomial-size circuits, provided gate descriptions are logspace-accessible in polynomial time and a depth bound D is supplied")

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual

namespace CatalyticNC2

theorem l1_uniform_program (U : CatalyticMatching.General.Machine) (k : ℕ) :
    ∃ (R c e q : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ (w : List Bool) (I : Instance),
        Evaluates U w [] I.encode (k * CatalyticMatching.General.logBudget w.length)
          ((w.length + 2) ^ k) →
        I.Valid →
        let b : ℕ := CatalyticMatching.General.logBudget w.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ W : ℕ, c * (b + L * Nat.log 2 (b + 2)) ≤ W →
          ∀ τ : List Bool, (L + 1) * (w.length + 2) ^ e ≤ τ.length →
            ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
              CatalyticMatching.Impl.Exec w W P (CatalyticMatching.Impl.initSt w τ) s' t ∧
              s'.cat = τ ∧ s'.out = [I.value] ∧
              t ≤ (w.length + 2) ^ q * 2 ^ (q * (L * Nat.log 2 (b + 2))) := by sorry

end CatalyticNC2
