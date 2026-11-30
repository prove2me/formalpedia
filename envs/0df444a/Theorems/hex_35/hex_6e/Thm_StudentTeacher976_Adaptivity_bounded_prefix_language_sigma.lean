-- Prove2me | Theorems.hex_35.hex_6e.Thm_StudentTeacher976_Adaptivity_bounded_prefix_language_sigma
-- name    : StudentTeacher976.Adaptivity.bounded_prefix_language_sigma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:46.716322+00:00
-- url     : https://prove2.me/theorems/356ea176-e481-544a-9bd3-d5fd59b93b11
-- title:
--   Bounded witness-prefix queries lie in the next Sigma level
-- statement:
--   Let $i\ge0$, let $W(x,w)$ be a binary-word predicate whose encoded graph belongs to $\Delta_{i+1}^p$, and let $b$ be a polynomial with nonnegative integer coefficients. The language of pairs consisting of an input and an extendable witness prefix lies in $\Sigma_{i+1}^p$:
--
--   $$
--   \{\langle x,p\rangle:\exists w\in\{0,1\}^{b(|x|)},\ p\preceq w\ \land\ W(x,w)\}
--   \in\Sigma_{i+1}^p.
--   $$
--
--   Here $p\preceq w$ means that $p$ is the initial segment of $w$ of length $|p|$. Malformed pair encodings are rejected. The statement includes empty inputs, zero-width witnesses, prefixes that are too long, and predicates with no witnesses. It imposes no totality or hardness hypothesis.
--
--   This is the prefix-language membership step in search-to-decision. The witness width depends on the original input length, while the decision machine receives the longer encoded pair; exact polynomial padding relates those lengths.
-- source:
--   Boaz Barak, Introduction to Theoretical Computer Science, §16.1, Theorem16.1 proof, printedp.504/PDFp.4, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf: STARTSWITH_V is in NP by guessing the remaining witness bits. Relativized to a fixed Sigma_i oracle and expressed with exact polynomial padding in the mission model. Mission use: Ježil–Tsintsilidas, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1p19 witness presentations and Theorem1.4p7 hierarchy/advice interface.

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.bounded_prefix_language_sigma (i : ℕ) (W : Word → Word → Prop)
    (hW : {s | ∃ x w,s=tup [x,w] ∧ W x w}∈Delta i) (b : Polynomial ℕ) :
    {s | ∃ x p,s=tup [x,p] ∧
      ∃ w : Word,w.length=b.eval x.length ∧ p=w.take p.length ∧ W x w}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
