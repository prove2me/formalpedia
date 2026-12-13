-- Prove2me | Theorems.hex_2a.hex_cf.Thm_CatalyticLorenzRE_lemma_11
-- name    : CatalyticLorenzRE.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:46.880401+00:00
-- url     : https://prove2.me/theorems/2acfdb04-38c5-5a83-a1a1-854c26f52783
-- title:
--   Lemma 11 — classical brackets h_{X⁻ₙ} ⩽ h ⩽ h_{X⁺ₙ} in L_R with vanishing gap, preserving an initial segment 1 − γ
-- statement:
--   **Lemma 11** (Classical brackets). Let $h$ be admissible and vanish for $\gamma\ge R$. There are sequences of finite classical pairs $X^-_n,X^+_n\in L_R$ (alphabet sizes depending on $n$) with $h_{X^-_n}\le h\le h_{X^+_n}$ on $[0,\infty)$ and $\|h_{X^+_n}-h_{X^-_n}\|_\infty\to0$. If moreover $h(\gamma)=1-\gamma$ on $[0,\delta]$ for some $0<\delta<1$, the brackets can be chosen equal to $1-\gamma$ on $[0,\delta]$, and then every likelihood ratio $p_x/q_x$ ($q_x>0$) of every bracket lies in $[\delta,R]$.
--
--   Differences from the source:
--   - encoding: ‖f_n − g‖∞ → 0 → `UnifConv`: ∀ ε > 0, ∃ N, ∀ n ⩾ N, ∀ γ ⩾ 0, |f_n(γ) − g(γ)| ⩽ ε; reason: equivalent to convergence of the sup distance to 0
--   - encoding: R in "vanish for γ ⩾ R" (L_R is defined for R ⩾ 1) → no hypothesis R ⩾ 1; reason: an admissible curve satisfies h ⩾ e > 0 on [0,1), so vanishing for γ ⩾ R forces R ⩾ 1; nothing is excluded
--   - encoding: likelihood ratios in [δ, R] → δ q_x ⩽ p_x for q_x > 0, together with p_x ⩽ R q_x from L_R; reason: the ratio p_x/q_x is defined where q_x > 0
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 11, p. 10

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 11** (Classical brackets for admissible curves; arXiv:2607.01712v4, Lemma 11 and (A.4),
p. 10). Let `h` be admissible and vanish for `γ ⩾ R`. There are finite classical pairs
`X⁻ₙ, X⁺ₙ ∈ L_R` with `h_{X⁻ₙ} ⩽ h ⩽ h_{X⁺ₙ}` and `‖h_{X⁺ₙ} - h_{X⁻ₙ}‖∞ → 0`. If moreover
`h(γ) = 1 - γ` on `[0, δ]` for some `0 < δ < 1`, both brackets can be chosen to agree with that
segment, and then all their likelihood ratios `pₓ/qₓ` (`qₓ > 0`) lie in `[δ, R]`. -/
theorem lemma_11 (h : ℝ → ℝ) (R : ℝ) (hh : IsAdmissible h) (hR : VanishesFrom h R) :
    (∃ Xm Xp : ℕ → CPair, (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
      (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
      UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0)) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → (∀ γ ∈ Set.Icc (0 : ℝ) δ, h γ = 1 - γ) →
      ∃ Xm Xp : ℕ → CPair, (∀ n, (Xm n).InLR R ∧ (Xp n).InLR R) ∧
        (∀ n, ∀ γ : ℝ, 0 ≤ γ → (Xm n).curve γ ≤ h γ ∧ h γ ≤ (Xp n).curve γ) ∧
        UnifConv (fun n γ => (Xp n).curve γ - (Xm n).curve γ) (fun _ => 0) ∧
        (∀ n, ∀ γ ∈ Set.Icc (0 : ℝ) δ, (Xm n).curve γ = 1 - γ ∧ (Xp n).curve γ = 1 - γ) ∧
        (∀ n x, 0 < (Xm n).q x → δ * (Xm n).q x ≤ (Xm n).p x) ∧
        (∀ n x, 0 < (Xp n).q x → δ * (Xp n).q x ≤ (Xp n).p x) := by sorry

end CatalyticLorenzRE
