-- Prove2me | Theorems.hex_3a.hex_80.Thm_OAI_NumberTheory_ABC_Effective_explicit_abc_bound
-- name    : OAI.NumberTheory.ABC.Effective.explicit_abc_bound
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T15:03:03.660604+00:00
-- url     : https://prove2.me/theorems/3a80afcc-4ebf-5aac-8810-7829216dc6b2
-- title:
--   Theorem A (Effective abc) — an explicit multiplier K_ε with c ≤ K_ε rad(abc)^{1+ε}
-- statement:
--   OpenAI, p. 1: “We give an explicit threshold for $c$ beyond which $c \le \mathrm{rad}(abc)^{1+\varepsilon}$. Put $\mathrm{tow}_0(t) = t$ and $\mathrm{tow}_{j+1}(t) = 2^{\mathrm{tow}_j(t)}$ for $j \ge 0$. **Theorem A** (Effective $abc$). Let $\varepsilon > 0$ be real and put $N = 1 + \lceil 1/\varepsilon \rceil$. For all coprime positive integers $a, b, c$ with $a + b = c$, $c \le \max\{\mathrm{tow}_6(10^{15}N),\ \mathrm{rad}(abc)^{1+\varepsilon}\}$. In particular $c \le K_\varepsilon\, \mathrm{rad}(abc)^{1+\varepsilon}$ with $K_\varepsilon = \mathrm{tow}_6(10^{15}N)$. For rational $\varepsilon > 0$ the least possible $K_\varepsilon$ is computable.”
--
--   The statement: for every real $\delta > 0$ and all natural numbers $a, b, c$ with $a > 0$, $b > 0$, $a + b = c$ and $a$, $b$ coprime (`Nat.Coprime a b`), the real number $c$ is at most `cutoff δ` times $\mathrm{rad}(abc)^{1+\delta}$ (real power), where `radical` and `cutoff` are the bundles' `OAI.NumberTheory.ABC.radical` and `OAI.NumberTheory.ABC.Effective.cutoff`. It is OpenAI's comparator statement `explicit_abc_bound`, unchanged apart from its docstring.
--
--   *Formalization note.* The explicit multiplier of this Lean statement is OpenAI's `cutoff δ` $= 3^{\mathrm{heightThreshold}(\delta/(1+2\delta))}$ of the bundle [`Def_ABCEffective`](https://prove2.me/theorems/3d0e4b22-25ed-53aa-8bcf-0809d03e97fd), not the printed $K_\varepsilon = \mathrm{tow}_6(10^{15}N)$ with $N = 1 + \lceil 1/\varepsilon \rceil$, and the paper does not state the Lean's constants. The statement is the multiplicative form, as the paper passes to it on p. 59: “Since both entries of the maximum in (1.1) are at least one, their product gives the asserted multiplicative bound.” It has no separate maximum form. The increment is called $\delta$ in the Lean and $\varepsilon$ in the paper, and the coprimality hypothesis is stated for $a$ and $b$.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 1, Theorem A (1.1); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

import Definitions.hex_3d.hex_0e.Def_ABCEffective

namespace OAI.NumberTheory.ABC.Effective

theorem explicit_abc_bound (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) := by
  sorry

end OAI.NumberTheory.ABC.Effective
