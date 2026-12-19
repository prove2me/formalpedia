-- Prove2me | Theorems.hex_39.hex_c3.Thm_AutobidInapprox_lemma_3_8_approx
-- name    : AutobidInapprox.lemma_3_8_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:36:54.256399+00:00
-- url     : https://prove2.me/theorems/39c356ac-64a0-5048-9f8c-611765014bb2
-- title:
--   Lemma 3.8 (NAND gadget) for $\beta$-approximate equilibria with simulated reserve prices
-- statement:
--   This is Lemma 3.8 (negation of conjunction, the NAND gadget) for **approximate** autobidding equilibria (Definition 2.5), with the reserve prices of Table 2 simulated by embedded Li–Tang gadgets (Appendix B, Lemma B.1).
--
--   Let $I$ be an instance with multiplier cap $M$, and let $\varepsilon>0$. The instance contains:
--
--   1. **The NAND gadget** of Table 2 (with $\eta=1$), on four pairwise distinct items $i_1,i_2,i_3,i_4$:
--      - an input autobidder $a$ that values $i_1$ at $1/(2M)$, and an input autobidder $b$ that values $i_2$ at $1/(2M)$;
--      - an output autobidder $o\neq a,b$ that values $i_1,i_2,i_3,i_4$ at $\tfrac12+\varepsilon$, $\tfrac12+\varepsilon$, $1$ and $1/(2M)$, and every other item at $0$.
--
--      Apart from $a$ and $o$, nobody values $i_1$; apart from $b$ and $o$, nobody values $i_2$.
--   2. **A reserve gadget on $i_3$**: auxiliary autobidders $A_3\neq B_3$ and auxiliary items $j_{31}\neq j_{32}$ (both different from $i_3$) arranged as in Table 6 with reserve value $r=1+3\varepsilon$. So $A_3$ values $(j_{31},j_{32},i_3)$ at $(0,2r,r)$, $B_3$ values them at $(r/2,r,r/2)$, both value every other item at $0$, and nobody else values $j_{31}$ or $j_{32}$. Apart from $A_3$, $B_3$ and $o$, nobody values $i_3$.
--   3. **A reserve gadget on $i_4$** of the same form, with autobidders $A_4\neq B_4$, items $j_{41}\neq j_{42}$ and reserve value $r=\tfrac12$. Apart from $A_4$, $B_4$ and $o$, nobody values $i_4$.
--
--   The output $o$ is distinct from $A_3,B_3,A_4,B_4$. Assume
--
--   $$
--   0\le\beta<\tfrac16,\qquad \beta(2+3\varepsilon)<\varepsilon,\qquad 1+3\varepsilon<(1-\beta)^4M,\qquad 2<(1-\beta)M,
--   $$
--
--   $$
--   (1+\beta)\Big(\frac{1+\varepsilon}{2M}+\frac12\Big)<1+2\varepsilon,\qquad (1+\beta)\Big(\frac{1+\varepsilon}{2M}+\frac12+\frac{1+3\varepsilon}{(1-\beta)^2}\Big)<2+2\varepsilon.
--   $$
--
--   Then in every $\beta$-approximate autobidding equilibrium with multipliers $m$:
--
--   1. if both inputs are **high**, $m_a=m_b=M$, then the output is low: $(1-\beta)^3\,m_o\le 1+3\varepsilon$;
--   2. if $m_a\le 1+\varepsilon$, then the output is high: $m_o\ge(1-\beta)M$;
--   3. if $m_b\le 1+\varepsilon$, then the output is high: $m_o\ge(1-\beta)M$.
--
--   This is the approximate counterpart of the NAND behaviour of Lemma 3.8. Together with the [approximate NOT gadget](p2m:theorem/00119b88-fb9b-5a8b-a5e9-ee22bba70c80) it gives the AND gadget used to encode the constraints of the main reduction (Theorem 3.1 and Remark 2.7). It combines the NAND-gadget lemmas for given prices ([both inputs high](p2m:theorem/daeb3fda-f015-5a36-964d-d1aa3507796d), [one input low](p2m:theorem/9cf107bb-9ae2-5ecd-a1b3-36ff36895c15)) with the [simulated reserve price](p2m:theorem/9cf7045a-4fac-53fa-b58d-22f01b368636).
--
--   **Formalization Note** The input bids on $i_1$ and $i_2$ are $m_a/(2M)$ and $m_b/(2M)$; these are exactly the prices $o$ faces on those items. The hypothesis $2<(1-\beta)M$ is the requirement on $M$ in the approximate Lemma B.1.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.8 (p. 13; proof in Section A.2, pp. 27-28), Table 2; reserve prices simulated by Appendix B, Lemma B.1, Table 6, footnote 13; Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma 3.8 (negation of conjunction, NAND) for approximate equilibria, with simulated reserve prices**
(arXiv:2602.09110v1, Lemma 3.8, p. 13, proof in Section A.2, pp. 27–28, Table 2; reserve prices simulated by the
gadget of Appendix B, Lemma B.1 and footnote 13; Definition 2.5 and Remark 2.7). Let `I` contain
the NAND gadget of Table 2: inputs `a` (valuing `i₁` at `1/(2M)`) and `b` (valuing `i₂` at
`1/(2M)`), and an output `o` valuing `i₁, i₂, i₃, i₄` at `1/2 + ε`, `1/2 + ε`, `1`, `1/(2M)`;
plus Li–Tang gadgets simulating reserve `1 + 3ε` on `i₃` and reserve `1/2` on `i₄`. Then in every
`β`-approximate equilibrium: both inputs `M` makes the output low, `(1 − β)³ m_o ≤ 1 + 3ε`; and
either input at most `1 + ε` makes the output high, `m_o ≥ (1 − β) M`. -/
theorem lemma_3_8_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β : ℝ)
    (a b o A₃ B₃ A₄ B₄ : N) (i₁ i₂ i₃ i₄ j₃₁ j₃₂ j₄₁ j₄₂ : S)
    (hoa : o ≠ a) (hob : o ≠ b) (hoA₃ : o ≠ A₃) (hoB₃ : o ≠ B₃) (hoA₄ : o ≠ A₄) (hoB₄ : o ≠ B₄)
    (hAB₃ : A₃ ≠ B₃) (hAB₄ : A₄ ≠ B₄)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄) (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (g3a : j₃₁ ≠ j₃₂) (g3b : j₃₁ ≠ i₃) (g3c : j₃₂ ≠ i₃)
    (g4a : j₄₁ ≠ j₄₂) (g4b : j₄₁ ≠ i₄) (g4c : j₄₂ ≠ i₄)
    -- the NAND gadget
    (va : I.val a i₁ = 1 / (2 * I.M)) (vi₁ : ∀ i, i ≠ a → i ≠ o → I.val i i₁ = 0)
    (vb : I.val b i₂ = 1 / (2 * I.M)) (vi₂ : ∀ i, i ≠ b → i ≠ o → I.val i i₂ = 0)
    (vo1 : I.val o i₁ = 1 / 2 + ε) (vo2 : I.val o i₂ = 1 / 2 + ε) (vo3 : I.val o i₃ = 1)
    (vo4 : I.val o i₄ = 1 / (2 * I.M))
    (vo0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → I.val o j = 0)
    -- the reserve gadget on i₃ (reserve value 1 + 3ε)
    (vA₃1 : I.val A₃ j₃₁ = 0) (vA₃2 : I.val A₃ j₃₂ = 2 * (1 + 3 * ε))
    (vA₃t : I.val A₃ i₃ = 1 + 3 * ε)
    (vB₃1 : I.val B₃ j₃₁ = (1 + 3 * ε) / 2) (vB₃2 : I.val B₃ j₃₂ = 1 + 3 * ε)
    (vB₃t : I.val B₃ i₃ = (1 + 3 * ε) / 2)
    (vA₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val A₃ j = 0)
    (vB₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ i₃ → I.val B₃ j = 0)
    (w₃1 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₁ = 0) (w₃2 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₂ = 0)
    (vi₃ : ∀ i, i ≠ A₃ → i ≠ B₃ → i ≠ o → I.val i i₃ = 0)
    -- the reserve gadget on i₄ (reserve value 1/2)
    (vA₄1 : I.val A₄ j₄₁ = 0) (vA₄2 : I.val A₄ j₄₂ = 1) (vA₄t : I.val A₄ i₄ = 1 / 2)
    (vB₄1 : I.val B₄ j₄₁ = 1 / 4) (vB₄2 : I.val B₄ j₄₂ = 1 / 2) (vB₄t : I.val B₄ i₄ = 1 / 4)
    (vA₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ i₄ → I.val A₄ j = 0)
    (vB₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ i₄ → I.val B₄ j = 0)
    (w₄1 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₁ = 0) (w₄2 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₂ = 0)
    (vi₄ : ∀ i, i ≠ A₄ → i ≠ B₄ → i ≠ o → I.val i i₄ = 0)
    -- parameters
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hβε : β * (2 + 3 * ε) < ε)
    (hM : 1 + 3 * ε < (1 - β) ^ 4 * I.M) (hM2 : 2 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2) < 1 + 2 * ε)
    (hB : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2 + (1 + 3 * ε) / (1 - β) ^ 2) < 2 + 2 * ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (m a = I.M → m b = I.M → (1 - β) ^ 3 * m o ≤ 1 + 3 * ε) ∧
      (m a ≤ 1 + ε → (1 - β) * I.M ≤ m o) ∧ (m b ≤ 1 + ε → (1 - β) * I.M ≤ m o)
 := by
  sorry

end AutobidInapprox
