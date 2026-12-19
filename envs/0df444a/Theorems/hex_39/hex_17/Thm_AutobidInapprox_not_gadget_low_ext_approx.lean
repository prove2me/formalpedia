-- Prove2me | Theorems.hex_39.hex_17.Thm_AutobidInapprox_not_gadget_low_ext_approx
-- name    : AutobidInapprox.not_gadget_low_ext_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:13:24.009665+00:00
-- url     : https://prove2.me/theorems/39177d68-09f8-5280-bd85-173d58ef1eda
-- title:
--   NOT gadget (Lemma 3.9), low input, (extended form) under $\beta$-approximate equilibria: $m_o\ge(1-\beta)M$
-- statement:
--   This is an **extended form** of [the NOT lemma](p2m:theorem/f886d1a5-f8ab-5884-bcff-7133d668ddc8). The output $o$ is allowed to value items outside the gadget, provided it wins no part of them. This is the situation when $o$ in turn bids in another gadget: for example, the output $m_{e,\sigma}$ of an AND gadget bids on the edge item of Table 4, which the edge autobidder always wins (cf. Lemma 3.7, conservative extensions).
--
--   This is the second case of the NOT gadget (Lemma 3.9, case $m\in[1,1+\epsilon]$) for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). As in the [first case](p2m:theorem/d8da342a-d874-5f65-ae9f-0d45ea9dcb18), the reserve prices of Table 3 are simulated (Appendix B), and the resulting price ranges are hypotheses.
--
--   Let $I$ be an instance with multiplier cap $M$, let $\epsilon>0$ and $0\le\beta<1$, and let $o$ be the output autobidder of a NOT gadget (Table 3, $\eta=1$). That is, $o$ values three distinct items $i_1,i_2,i_3$ at
--
--   $$
--   v_{o,i_1}=1+\epsilon,\qquad v_{o,i_2}=1,\qquad v_{o,i_3}=\frac1M,
--   $$
--
--   and, on every other item $j$, either $x_{o,j}=0$ or $v_{o,j}=0$: the output may value further items as long as it wins no part of them. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium of $I$, and write $p_j$ for the highest bid of the autobidders other than $o$ on item $j$. Assume:
--
--   1. the input autobidder has a low multiplier $m\le1+\epsilon$, so $p_{i_1}\le(1+\epsilon)/M$;
--   2. the simulated reserve on $i_2$ is at most $(1+2\epsilon)/(1-\beta)^2$, i.e. $p_{i_2}\le(1+2\epsilon)/(1-\beta)^2$;
--   3. the simulated reserve on $i_3$ is at least $1$, i.e. $p_{i_3}\ge1$.
--
--   Assume also
--
--   $$
--   1<(1-\beta)M,\qquad (1+\beta)\frac{1+\epsilon}{M}<1+\epsilon,\qquad (1+\beta)\Big(\frac{1+\epsilon}{M}+\frac{1+2\epsilon}{(1-\beta)^2}\Big)<2+\epsilon .
--   $$
--
--   These hold, for instance, for small $\epsilon,\beta$ and $M\ge4$. Then the output multiplier is essentially maximal:
--
--   $$
--   m_o\ge(1-\beta)M .
--   $$
--
--   For $\beta=0$ this is the paper's conclusion $m_o=M$ (True) when the input is low (False).
--
--   **Formalization Note** The price $p_j$ is `I.highestOther m o j`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.9 (p. 14) and its proof in Section A.2 (p. 28, case m in [1, 1+eps]), Table 3; reserve prices simulated per Appendix B (Lemma B.1, footnote 13); Definition 2.5 and Remark 2.7; Lemma 3.7 (conservative extension)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **NOT gadget, second case, for approximate equilibria, extended form** (arXiv:2602.09110v1, Lemma 3.9 and its
proof, p. 28, case `m ∈ [1, 1 + ε]`; Table 3; Definition 2.5 and Remark 2.7). Let `o` be the output
autobidder of a NOT gadget inside an instance `I` (with `η = 1`): `o` values items `i₁, i₂, i₃` at
`1 + ε`, `1`, `1/M` and on every other item `o`
wins nothing or has value `0` (so `o` may also be an input of another gadget, e.g. bid on an edge
item, cf. Lemma 3.7). Suppose that in a `β`-approximate autobidding
equilibrium the input autobidder has a low multiplier, so that the highest competing bid faced by
`o` on `i₁` is at most `(1 + ε)/M`, and that the reserve prices of Table 3 are simulated
approximately: the highest competing bid on `i₂` is at most `(1 + 2ε)/(1 − β)²` and on `i₃` at
least `1`. If `1 < (1 − β) M`, `(1 + β)(1 + ε)/M < 1 + ε` and
`(1 + β)((1 + ε)/M + (1 + 2ε)/(1 − β)²) < 2 + ε`, then `m_o ≥ (1 − β) M`. -/
theorem not_gadget_low_ext_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (v1 : I.val o i₁ = 1 + ε) (v2 : I.val o i₂ = 1) (v3 : I.val o i₃ = 1 / I.M)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hMβ : 1 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / I.M) < 1 + ε)
    (hB : (1 + β) * ((1 + ε) / I.M + (1 + 2 * ε) / (1 - β) ^ 2) < 2 + ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : I.highestOther m o i₁ ≤ (1 + ε) / I.M)
    (hP2u : (1 - β) ^ 2 * I.highestOther m o i₂ ≤ 1 + 2 * ε)
    (hP3 : 1 ≤ I.highestOther m o i₃) :
    (1 - β) * I.M ≤ m o := by
  sorry

end AutobidInapprox
