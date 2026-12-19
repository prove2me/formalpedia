-- Prove2me | Theorems.hex_00.hex_11.Thm_AutobidInapprox_lemma_3_9_approx
-- name    : AutobidInapprox.lemma_3_9_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:32:29.346696+00:00
-- url     : https://prove2.me/theorems/00119b88-fb9b-5a8b-a5e9-ee22bba70c80
-- title:
--   Lemma 3.9 (NOT gadget) for $\beta$-approximate equilibria with simulated reserve prices
-- statement:
--   This is Lemma 3.9 (the NOT gadget) for **approximate** autobidding equilibria (Definition 2.5), with the reserve prices of Table 3 simulated by embedded Li–Tang gadgets (Appendix B, Lemma B.1).
--
--   Let $I$ be an instance with multiplier cap $M$, and let $\varepsilon>0$. The instance contains:
--
--   1. **The NOT gadget** of Table 3 (with $\eta=1$): an input autobidder $a$ that values item $i_1$ at $1/M$, and an output autobidder $o\neq a$ that values items $i_1,i_2,i_3$ (pairwise distinct) at $1+\varepsilon$, $1$ and $1/M$, and every other item at $0$. Apart from $a$ and $o$, nobody values $i_1$.
--   2. **A reserve gadget on $i_2$**: auxiliary autobidders $A_2\neq B_2$ and auxiliary items $j_{21}\neq j_{22}$ (both different from $i_2$) arranged as in Table 6 with reserve value $r=1+2\varepsilon$. So $A_2$ values $(j_{21},j_{22},i_2)$ at $(0,2r,r)$, $B_2$ values them at $(r/2,r,r/2)$, both value every other item at $0$, and nobody else values $j_{21}$ or $j_{22}$. Apart from $A_2$, $B_2$ and $o$, nobody values $i_2$.
--   3. **A reserve gadget on $i_3$** of the same form, with autobidders $A_3\neq B_3$, items $j_{31}\neq j_{32}$ and reserve value $r=1$. Apart from $A_3$, $B_3$ and $o$, nobody values $i_3$.
--
--   The output $o$ is distinct from $a,A_2,B_2,A_3,B_3$. Assume
--
--   $$
--   0\le\beta<\tfrac16,\qquad \beta(2+2\varepsilon)<\varepsilon,\qquad 1+2\varepsilon<(1-\beta)^4M,\qquad 2<(1-\beta)M,
--   $$
--
--   $$
--   (1+\beta)\,\frac{1+\varepsilon}{M}<1+\varepsilon,\qquad (1+\beta)\Big(\frac{1+\varepsilon}{M}+\frac{1+2\varepsilon}{(1-\beta)^2}\Big)<2+\varepsilon.
--   $$
--
--   Then in every $\beta$-approximate autobidding equilibrium with multipliers $m$:
--
--   1. if the input is **high**, $m_a=M$, then the output is low: $(1-\beta)^3\,m_o\le 1+2\varepsilon$;
--   2. if the input is **low**, $m_a\le 1+\varepsilon$, then the output is high: $m_o\ge(1-\beta)M$.
--
--   This is the approximate counterpart of the Boolean negation behaviour of Lemma 3.9 used to build the circuit of the main reduction (Theorem 3.1 and Remark 2.7). It combines the NOT-gadget lemmas for given prices ([high input](p2m:theorem/d8da342a-d874-5f65-ae9f-0d45ea9dcb18), [low input](p2m:theorem/f886d1a5-f8ab-5884-bcff-7133d668ddc8)) with the [simulated reserve price](p2m:theorem/9cf7045a-4fac-53fa-b58d-22f01b368636).
--
--   **Formalization Note** The input's bid on $i_1$ is $m_a/M$, and that is exactly the price $o$ faces on $i_1$. The hypothesis $2<(1-\beta)M$ is the requirement on $M$ in the approximate Lemma B.1.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.9 (p. 14; proof p. 28), Table 3; reserve prices simulated by Appendix B, Lemma B.1, Table 6, footnote 13; Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma 3.9 (Negation) for approximate equilibria, with simulated reserve prices**
(arXiv:2602.09110v1, Lemma 3.9, p. 14, proof p. 28, Table 3; reserve prices simulated by the gadget
of Appendix B, Lemma B.1 and footnote 13; Definition 2.5 and Remark 2.7). Let `I` contain:
* the NOT gadget of Table 3 (`η = 1`): an input autobidder `a` valuing item `i₁` at `1/M`, and an
  output autobidder `o` valuing `i₁, i₂, i₃` at `1 + ε`, `1`, `1/M` and every other item at `0`;
  besides `a` and `o`, nobody values `i₁`;
* a Li–Tang gadget `(A₂, B₂, j₂₁, j₂₂)` with reserve value `1 + 2ε` and target `i₂`, and a Li–Tang
  gadget `(A₃, B₃, j₃₁, j₃₂)` with reserve value `1` and target `i₃`; besides the gadget's two
  autobidders and `o`, nobody values `i₂` (resp. `i₃`).
If `ε > 0`, `0 ≤ β < 1/6`, `β(2 + 2ε) < ε`, `1 + 2ε < (1 − β)⁴ M`, `2 < (1 − β) M`,
`(1 + β)(1 + ε)/M < 1 + ε` and `(1 + β)((1 + ε)/M + (1 + 2ε)/(1 − β)²) < 2 + ε`, then in every
`β`-approximate autobidding equilibrium: if `m_a = M` then `(1 − β)³ m_o ≤ 1 + 2ε`; and if
`m_a ≤ 1 + ε` then `m_o ≥ (1 − β) M`. -/
theorem lemma_3_9_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (a o A₂ B₂ A₃ B₃ : N) (i₁ i₂ i₃ j₂₁ j₂₂ j₃₁ j₃₂ : S)
    (hoa : o ≠ a) (hoA₂ : o ≠ A₂) (hoB₂ : o ≠ B₂) (hoA₃ : o ≠ A₃) (hoB₃ : o ≠ B₃)
    (hAB₂ : A₂ ≠ B₂) (hAB₃ : A₃ ≠ B₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (g2a : j₂₁ ≠ j₂₂) (g2b : j₂₁ ≠ i₂) (g2c : j₂₂ ≠ i₂)
    (g3a : j₃₁ ≠ j₃₂) (g3b : j₃₁ ≠ i₃) (g3c : j₃₂ ≠ i₃)
    -- the NOT gadget
    (va : I.val a i₁ = 1 / I.M) (vi₁ : ∀ i, i ≠ a → i ≠ o → I.val i i₁ = 0)
    (vo1 : I.val o i₁ = 1 + ε) (vo2 : I.val o i₂ = 1) (vo3 : I.val o i₃ = 1 / I.M)
    (vo0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → I.val o j = 0)
    -- the reserve gadget on i₂ (reserve value 1 + 2ε)
    (vA₂1 : I.val A₂ j₂₁ = 0) (vA₂2 : I.val A₂ j₂₂ = 2 * (1 + 2 * ε))
    (vA₂t : I.val A₂ i₂ = 1 + 2 * ε)
    (vB₂1 : I.val B₂ j₂₁ = (1 + 2 * ε) / 2) (vB₂2 : I.val B₂ j₂₂ = 1 + 2 * ε)
    (vB₂t : I.val B₂ i₂ = (1 + 2 * ε) / 2)
    (vA₂0 : ∀ j, j ≠ j₂₁ → j ≠ j₂₂ → j ≠ i₂ → I.val A₂ j = 0)
    (vB₂0 : ∀ j, j ≠ j₂₁ → j ≠ j₂₂ → j ≠ i₂ → I.val B₂ j = 0)
    (w₂1 : ∀ i, i ≠ A₂ → i ≠ B₂ → I.val i j₂₁ = 0) (w₂2 : ∀ i, i ≠ A₂ → i ≠ B₂ → I.val i j₂₂ = 0)
    (vi₂ : ∀ i, i ≠ A₂ → i ≠ B₂ → i ≠ o → I.val i i₂ = 0)
    -- the reserve gadget on i₃ (reserve value 1)
    (vA₃1 : I.val A₃ j₃₁ = 0) (vA₃2 : I.val A₃ j₃₂ = 2) (vA₃t : I.val A₃ i₃ = 1)
    (vB₃1 : I.val B₃ j₃₁ = 1 / 2) (vB₃2 : I.val B₃ j₃₂ = 1) (vB₃t : I.val B₃ i₃ = 1 / 2)
    (vA₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val A₃ j = 0)
    (vB₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val B₃ j = 0)
    (w₃1 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₁ = 0) (w₃2 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₂ = 0)
    (vi₃ : ∀ i, i ≠ A₃ → i ≠ B₃ → i ≠ o → I.val i i₃ = 0)
    -- parameters
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hβε : β * (2 + 2 * ε) < ε)
    (hM : 1 + 2 * ε < (1 - β) ^ 4 * I.M) (hM2 : 2 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / I.M) < 1 + ε)
    (hB : (1 + β) * ((1 + ε) / I.M + (1 + 2 * ε) / (1 - β) ^ 2) < 2 + ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (m a = I.M → (1 - β) ^ 3 * m o ≤ 1 + 2 * ε) ∧ (m a ≤ 1 + ε → (1 - β) * I.M ≤ m o) := by
  sorry

end AutobidInapprox
