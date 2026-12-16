-- Prove2me | Theorems.hex_41.hex_a3.Thm_DenserPlanarSC_lemma_3
-- name    : DenserPlanarSC.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:38.73066+00:00
-- url     : https://prove2.me/theorems/41a3168b-89d8-540e-b2ad-dda5a1bef872
-- title:
--   Lemma 3 — a single $|CCZ\rangle$-injection error at a non-level-1 node is absorbed by the in-place, timely skew-data update (C7)
-- statement:
--   Let $n\ge0$, let $\mathrm{data}$ be a table of $w$-bit words with skew data $s$, and let $p<2^n$ be a non-level-1 node ($\mathrm{par}(p)\ne0$) whose AND gate is implemented by $|CCZ\rangle$ injection with outcomes $(m_1[p],m_2[p])$, all other nodes having $m_1=m_2=0$; the erroneous control at $p$ feeds the controls of its descendants. Let $s'$ be obtained from $s$ by the in-place update (C7):
--   $$s'[d\oplus\mathrm{pbit}(p)]\mathrel{\oplus}=s[d]\ (m_1[p]=1),\quad s'[d\oplus\mathrm{par}(p)]\mathrel{\oplus}=s[d]\ (m_2[p]=1),\quad s'[d\oplus p]\mathrel{\oplus}=s[d]\ (m_1[p]=m_2[p]=1)$$
--   for each $d\in\mathrm{sub}(p)$. Then the circuit with skew data $s'$ and no feed-forward corrections loads $\mathrm{data}[x]$ for every $x<2^n$. Moreover every correction target $d'$ satisfies $d'<p$, hence $d'\notin\mathrm{sub}(p)$ (the update is in-place) and $d'$ is smaller than every node of $\mathrm{sub}(p)$, so it is loaded after all of $\mathrm{sub}(p)$ in the decreasing-order traversal (the update is timely).
--
--   Differences from the source:
--   - reading: (C6) $\tilde a_p=(x_{b(p)}\oplus m_1[p])\cdot(a_{\mathrm{par}(p)}\oplus m_2[p])$ with the parent's correct control → the parent's physical control $\tilde a_{\mathrm{par}(p)}$, so the error at $p$ propagates to every descendant; reason: the proof uses exactly this ("the error at node $p$ propagates to every descendant", (C10)); with the literal (C6) at descendants the lemma fails (e.g. $n=4$, error at node 6)
--   - reading: "$d'$ is loaded after $\mathrm{sub}(p)$ in the decreasing-order traversal" → $d'<d$ for every $d\in\mathrm{sub}(p)$; reason: loads are in decreasing node order
--   - encoding: data words and $\oplus$ → $\mathbb F_2^w$ with addition; nodes and selections as natural numbers $<2^n$ with bitwise operations; reason: identical arithmetic
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 3 and its proof, pp. 75-76

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

/-- **Lemma 3**, arXiv:2605.30455v1, pp. 75-76, eq. (C7).

Let `n` be the number of selection bits, `data` a table of `w`-bit words and `s` its skew data
(Möbius transform). Let `p < 2^n` be a non-level-1 node (`par(p) ≠ 0`) whose `|CCZ⟩` injection has
outcomes `(m1, m2)`, all other nodes having outcomes `(0, 0)` (errors at `p` propagate to the
physical controls of its descendants). With `s'` obtained from `s` by the in-place update (C7),
the circuit with skew data `s'` and no feed-forward correction loads `data[x]` for every selection
`x < 2^n`. Moreover every correction target `d'` (`d ⊕ pbit(p)`, `d ⊕ par(p)`, `d ⊕ p` for
`d ∈ sub(p)`) satisfies `d' < p`, hence `d' ∉ sub(p)` (in-place) and `d'` is smaller than every node
of `sub(p)`, i.e. it is loaded after all of `sub(p)` in the decreasing-order traversal (timely). -/
theorem lemma_3 (n w : ℕ) (data : ℕ → Word w) (p : ℕ) (hp : p < 2 ^ n) (hpar : par p ≠ 0)
    (m1 m2 : Bool) :
    (∀ x < 2 ^ n,
      qromOutput n (singleError p m1 m2) (c7Update n p m1 m2 (skewData data)) x = data x) ∧
    (∀ d ∈ subNodes n p, ∀ t ∈ c7Targets p d m1 m2,
      t < p ∧ t ∉ subNodes n p ∧ ∀ d' ∈ subNodes n p, t < d') := by sorry

end DenserPlanarSC
