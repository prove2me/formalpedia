-- Prove2me | Theorems.hex_28.hex_28.Thm_AdiabaticQPE_lemma_3
-- name    : AdiabaticQPE.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:31.90661+00:00
-- url     : https://prove2.me/theorems/28288fda-9608-5191-977c-045a854e1103
-- title:
--   Lemma 3 — weighted $L^\infty/L^1$ product calculus, constants independent of $Z$
-- statement:
--   Fix $q>1$ and let $I=[0,Z]$. A smooth $X:I\to\mathbb C^{2\times2}$ has **weighted order** $\mu\ge0$ with constants $B,R$ if $\|X^{(r)}\|_\infty\le BR^rM_{\mu+r}$ for all $r\ge0$ (31) and $\|X^{(r)}\|_1\le BR^rM_{\mu+r}$ whenever $\mu+r\ge1$ (32).
--
--   **Claim.** If $X$ has weighted order $\mu$ with constants $B_X,R_X$ and $Y$ has weighted order $\eta$ with constants $B_Y,R_Y$, then $XY$ has weighted order $\mu+\eta$ with constants $B,R$ depending only on $B_X,R_X,B_Y,R_Y,\mu,\eta$ and $q$; in particular $B,R$ do not depend on $Z$. The same holds for every fixed finite ordered product $X_1X_2\cdots X_p$: if $X_i$ has weighted order $\mu_i$ with constants $B_i,R_i$, the product has weighted order $\sum_i\mu_i$ with constants depending only on the $(\mu_i,B_i,R_i)$ and $q$.
--
--   The independence of the constants from the interval length is the point of the lemma: the rescaled gap-time interval of the comparator has length of order $\nu^{-1}$.
--
--   **Formalization Note** Norms are spectral norms; derivatives are entrywise and within $[0,Z]$; $\|\cdot\|_1$ is the integral over $[0,Z]$.
--
--   Differences from the source:
--   - reading: constants 'depending only on the previous constants and on $q$' → $\exists B,R>0$ chosen before $Z>0$ and before $X,Y$; reason: the paper states that no constant grows with the interval length (p. 9)
--   - encoding: constants $B,R$ and an interval $[0,Z]$ → $B,R>0$ and $Z>0$; reason: constants of a growth bound are positive; $[0,Z]$ is a nondegenerate interval
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Lemma 3, p. 9

import Mathlib
import Definitions.hex_65.hex_c4.Def_AdiabaticQPE_WeightedOrder

namespace AdiabaticQPE

/-- **Lemma 3 (Weighted L∞/L¹ product calculus)**, arXiv:2605.22770v1, p. 9.
If `X` has weighted order `μ` (constants `B_X, R_X`) and `Y` has weighted order `η`
(constants `B_Y, R_Y`) on `[0, Z]`, then `XY` has weighted order `μ + η` with constants `B, R`
that depend only on the previous constants and on `q` — not on the interval length `Z`.
The same holds for every fixed finite ordered product `X₁ X₂ ⋯ X_p`. -/
theorem lemma_3 (q : ℝ) (hq : 1 < q) :
    (∀ (μ η : ℕ) (BX RX BY RY : ℝ), 0 < BX → 0 < RX → 0 < BY → 0 < RY →
      ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ Z : ℝ, 0 < Z →
        ∀ X Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          HasWeightedOrder q Z μ BX RX X → HasWeightedOrder q Z η BY RY Y →
          HasWeightedOrder q Z (μ + η) B R (fun z => X z * Y z)) ∧
    (∀ (p : ℕ) (μ : Fin p → ℕ) (Bs Rs : Fin p → ℝ), (∀ i, 0 < Bs i) → (∀ i, 0 < Rs i) →
      ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ Z : ℝ, 0 < Z →
        ∀ X : Fin p → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ i, HasWeightedOrder q Z (μ i) (Bs i) (Rs i) (X i)) →
          HasWeightedOrder q Z (∑ i, μ i) B R (fun z => (List.ofFn fun i => X i z).prod)) := by sorry

end AdiabaticQPE
