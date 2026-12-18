-- Prove2me | Theorems.hex_25.hex_51.Thm_SelectionBiasReg_lemma_C_5
-- name    : SelectionBiasReg.lemma_C_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:29.655048+00:00
-- url     : https://prove2.me/theorems/255160bd-7530-52c5-9e95-39266f62ac4c
-- title:
--   Lemma C.5 — sup-norm $\zeta$-cover of $\{\langle w,\cdot\rangle:\|w\|_2\le B\}$ of size $(1+2BR/\zeta)^d$
-- statement:
--   Let $\mathcal X\subseteq\mathbb R^d$ with $\sup_{x\in\mathcal X}\|x\|_2\le R$, $B>0$, $BR\le1$ and $F=\{x\mapsto\langle w,x\rangle:\|w\|_2\le B\}$. For every $\zeta>0$ there is a finite $F_\zeta\subseteq F$ such that every $f\in F$ has some $\tilde f\in F_\zeta$ with $\|f-\tilde f\|_\infty\le\zeta$, and $|F_\zeta|\le(1+2BR/\zeta)^d$.
--
--   Differences from the source:
--   - reading: $\sup_{x\in\mathcal X}\|x\|_2\le R<\infty$ → $R\ge0$ and $\|x\|\le R$ on $\mathcal X$; reason: $R$ is a radius; $R<0$ would force $\mathcal X=\emptyset$
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma C.5, p. 58

import Mathlib
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma C.5 (Existence of finite cover)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Lemma C.5, p. 58). In the construction of the proof of Theorem C.4
(`X ⊆ ℝ^d` with `sup_{x ∈ X} ‖x‖₂ ≤ R`, `B > 0`, `BR ≤ 1`,
`F = {f_w(x) = ⟨w, x⟩ : ‖w‖₂ ≤ B}`): for every `ζ > 0` there is a finite `F_ζ ⊆ F` such that every
`f ∈ F` has some `f̃ ∈ F_ζ` with `‖f − f̃‖_∞ ≤ ζ`, and one can ensure `|F_ζ| ≤ (1 + 2BR/ζ)^d`.

**Formalization Note.** The covariate space is the subtype `Xs`; `‖·‖_∞` is the supremum over
`Xs`, written pointwise. `R ≥ 0` is the radius of `Xs` (implicit in the paper). -/
theorem lemma_C_5 {d : ℕ} (Xs : Set (Rd d)) (R B : ℝ) (hR : 0 ≤ R) (hXs : ∀ x ∈ Xs, ‖x‖ ≤ R)
    (hB : 0 < B) (hBR : B * R ≤ 1) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ Fζ : Finset (Xs → ℝ), (↑Fζ : Set (Xs → ℝ)) ⊆ c4F Xs B ∧
      (∀ f ∈ c4F Xs B, ∃ g ∈ Fζ, ∀ x : Xs, |f x - g x| ≤ ζ) ∧
      (Fζ.card : ℝ) ≤ (1 + 2 * B * R / ζ) ^ d := by sorry

end SelectionBiasReg
