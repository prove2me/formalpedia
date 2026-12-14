-- Prove2me | Theorems.hex_42.hex_79.Thm_CatalyticNC2_word_translator
-- name    : CatalyticNC2.word_translator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:38:52.009897+00:00
-- url     : https://prove2.me/theorems/42791e74-b6b0-5f70-8ff3-da29111385a8
-- title:
--   The batch translator for one matrix word: the schedule adds $T^{(d)}$ and restores all banks
-- statement:
--   This is the correctness of the $d$-level algorithm of Section 4 for one matrix word.
--
--   Let $d\ge 2$, $w=2^d-1$, and let $M_i(v)$, $i<w$, be $W\times W$ matrices over $\mathbb{F}_2$ depending on a vector $v$ in an $\mathbb{F}_2$-vector space, affinely in the sense that
--
--   $$M_i(v)=M_i(0)+M_i(r)+M_i(r+v)\qquad\text{for all }i,r,v.$$
--
--   Let $\mathrm{ord}$ be a balanced system of cyclic orders, and let $A^{(j)}$ and $T^{(j)}$ be the level operators and true tables built from these data. Start from any buffer $R$ and any banks $Y^{(j)}$ of mask tables in which every table $Y^{(j)}_B$ depends only on the boundary states of $B$. Fix a hidden vector $h$ and run the full schedule for top level $d$, in which the step at level $j$ adds $A^{(j)}(Y^{(j-1)},0)+A^{(j)}(Y^{(j-1)},R)$ into bank $j$, replaces $R$ by $R+h$, and adds $A^{(j)}(Y^{(j-1)},R)$ into bank $j$. Then afterwards
--
--   $$R'=R,\qquad Y'^{(j)}=Y^{(j)}\ \ (j\ne d),\qquad Y'^{(d)}=Y^{(d)}+T^{(d)}(h).$$
--
--   So the output bank receives the true tables of level $d$, in particular the product $M_0(h)\cdots M_{w-1}(h)$, while the buffer and every interior bank are restored exactly, whatever they contained.
--
--   **Formalization Note** The statement combines the Pivot Identity, the bilinearity of gluing and the abstract schedule theorem. The assumption $w=2^d-1$ is the source's padding of the word to this length.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7 to 8, Section 4, paragraphs "The general d-level algorithm" and "Exact restoration in 4d - 4 calls"

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator

namespace CatalyticNC2

theorem word_translator {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {w W d : ℕ}
    (hd : 2 ≤ d) (hw : w = 2 ^ d - 1)
    (Mh : V → Fin w → Matrix (Fin W) (Fin W) (ZMod 2))
    (hMh : ∀ (i : Fin w) (r v : V), Mh v i = Mh 0 i + Mh r i + Mh (r + v) i)
    (ord : Finset (Fin w) → ℕ → Fin w) (hord : IsBalancedSystem ord)
    (h : V) (s : SchedState V (Finset (Fin w) → Table w W))
    (hs : ∀ (j : ℕ) (B : Finset (Fin w)), LivesOn (s.bank j B) B) :
    (runLevels (levelOp Mh ord) h (fullSchedule d) s).buf = s.buf ∧
      (∀ j, j ≠ d →
        (runLevels (levelOp Mh ord) h (fullSchedule d) s).bank j = s.bank j) ∧
      (runLevels (levelOp Mh ord) h (fullSchedule d) s).bank d =
        s.bank d + levelTrue Mh d h := by sorry

end CatalyticNC2
