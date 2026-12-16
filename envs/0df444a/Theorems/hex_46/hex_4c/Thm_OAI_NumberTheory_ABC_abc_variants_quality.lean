-- Prove2me | Theorems.hex_46.hex_4c.Thm_OAI_NumberTheory_ABC_abc_variants_quality
-- name    : OAI.NumberTheory.ABC.abc.variants.quality
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:01:37.833051+00:00
-- url     : https://prove2.me/theorems/464c76a8-25d1-5186-b1e9-0fb3b11d0c3d
-- title:
--   §1.4 — only finitely many triples have quality above 1 + ε
-- statement:
--   OpenAI, p. 3: “A bound for the minimal discriminant by a fixed power of the conductor naturally suggests asking whether $\log c/\log \mathrm{rad}(abc)$ is bounded. The sharper conjecture asks whether its limit superior as $c$ tends to infinity is at most one.”
--
--   The statement: for every real $\varepsilon > 0$ the set of triples $(a, b, c)$ of natural numbers with $a > 0$, $b > 0$, $c > 0$, $\{a, b, c\}$ pairwise coprime, $a + b = c$ and `quality a b c` $> 1 + \varepsilon$ is finite, where `quality a b c` $= \log c/\log \mathrm{rad}(abc)$ ([`Def_ABCRadical`](https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706)). It is OpenAI's comparator statement `abc.variants.quality`, unchanged apart from its docstring.
--
--   *Formalization note.* The paper poses the limit-superior question and does not state this finiteness form; the paper does not use the word “quality” either, and writes the quotient $\log c/\log \mathrm{rad}(abc)$, which the Lean's bundle names `quality`. The Lean's form is for each $\varepsilon > 0$ a finiteness of triples, where the paper's sentence is about the limit superior as $c$ tends to infinity of that quotient; for a given $c$ only finitely many triples $(a, b, c)$ with $a + b = c$ exist. The Lean's `quality` is the real quotient of logarithms of the bundle, with Lean's real division, so it is $0$ where the printed quotient would have a zero denominator.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 3, §1.4 (the exponent of the radical); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ClassicalABC.lean (result family 383), Apache License 2.0

import Definitions.hex_bf.hex_e6.Def_ABCRadical

namespace OAI.NumberTheory.ABC

theorem abc.variants.quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  sorry

end OAI.NumberTheory.ABC
