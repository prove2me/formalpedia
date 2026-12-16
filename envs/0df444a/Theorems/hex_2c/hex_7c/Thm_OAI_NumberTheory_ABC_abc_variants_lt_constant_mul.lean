-- Prove2me | Theorems.hex_2c.hex_7c.Thm_OAI_NumberTheory_ABC_abc_variants_lt_constant_mul
-- name    : OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:00:30.097274+00:00
-- url     : https://prove2.me/theorems/2c7c2594-c534-5b12-9fdf-21995ad0034a
-- title:
--   Theorem A (in particular) — c < K_ε rad(abc)^{1+ε} for some K_ε
-- statement:
--   OpenAI, p. 1: “The $abc$ conjecture of Masser and Oesterlé [29], [33, Section I.3, Conjecture 3] asks for a bound $c \le K_\varepsilon\, \mathrm{rad}(abc)^{1+\varepsilon}$ for every $\varepsilon > 0$.” And, after Theorem A: “In particular $c \le K_\varepsilon\, \mathrm{rad}(abc)^{1+\varepsilon}$ with $K_\varepsilon = \mathrm{tow}_6(10^{15}N)$.”
--
--   The statement: for every real $\varepsilon > 0$ there is a real number $K$ such that for all natural numbers $a, b, c$ with $a > 0$, $b > 0$, $c > 0$, the set $\{a, b, c\}$ pairwise coprime and $a + b = c$, one has $c < K \cdot \mathrm{rad}(abc)^{1+\varepsilon}$ (real power, `radical` of [`Def_ABCRadical`](https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706)). It is OpenAI's comparator statement `abc.variants.lt_constant_mul`, unchanged apart from its docstring.
--
--   *Formalization note.* The inequality is strict, where the paper's is $\le$, and the multiplier $K$ is only asserted to exist; the paper's explicit value is in the goal's statement, [`explicit_abc_bound`](https://prove2.me/theorems/3a80afcc-4ebf-5aac-8810-7829216dc6b2), with the Lean's own constant. Coprimality is that of the three numbers $a, b, c$ pairwise.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 1, Theorem A, "In particular"; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ClassicalABC.lean (result family 383), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_bf.hex_e6.Def_ABCRadical

namespace OAI.NumberTheory.ABC

theorem abc.variants.lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  sorry

end OAI.NumberTheory.ABC
