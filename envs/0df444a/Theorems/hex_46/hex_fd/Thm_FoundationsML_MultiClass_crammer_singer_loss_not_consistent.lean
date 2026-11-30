-- Prove2me | Theorems.hex_46.hex_fd.Thm_FoundationsML_MultiClass_crammer_singer_loss_not_consistent
-- name    : FoundationsML.MultiClass.crammer_singer_loss_not_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:59:31.604342+00:00
-- url     : https://prove2.me/theorems/46fde0b5-7ea0-5d79-b29f-d593599718b8
-- title:
--   The Crammer–Singer loss is not consistent: Lemma 12 ($\min\psi=1$), Theorem 7, and every label is a strict near-minimizer when $\max_y p_y\le\tfrac12$
-- statement:
--   This is Theorem 7 and Lemma 12 of Long and Servedio (*Consistency versus realizable $H$-consistency for multiclass classification*, ICML 2013, Section 3 and Appendix A): the Crammer–Singer loss is not consistent. The theorem also contains a generalization of Lemma 12 to any number of classes.
--
--   **The source of Appendix A.** The domain is a single point and $k=3$, with label probabilities $p=(3/7,2/7,2/7)$. For scores $u=(u_1,u_2,u_3)$, the expected Crammer–Singer loss is
--   $$
--   \psi(u)=\tfrac37[1-u_1+\max\{u_2,u_3\}]_++\tfrac27[1-u_2+\max\{u_1,u_3\}]_++\tfrac27[1-u_3+\max\{u_1,u_2\}]_+,
--   $$
--   where $[z]_+=\max\{z,0\}$.
--
--   **Statement.**
--
--   1. (Lemma 12.) $\psi(u)\ge1$ for all $u\in\mathbb R^3$, and $\psi(1,1,1)=1$.
--   2. (Theorem 7.) For every $\delta>0$:
--      - the scores $g=(1,1,1+\delta/2)$ satisfy $\psi(g)<1+\delta$, so they $\delta$-minimize the expected loss;
--      - label $3$ is the unique maximizer of $g$;
--      - predicting label $3$ errs with probability $1-p_3=5/7$, which exceeds the Bayes error $1-p_1=4/7$ by $1/7$, and label $1$ is Bayes optimal.
--
--      So no $\delta>0$ forces $\delta$-minimizers to be Bayes-consistent.
--   3. (Generalization.) Let $k\ge2$, and let $q$ be a probability vector on $\{1,\dots,k\}$ with $q_y\le\frac12$ for every $y$. Write
--   $$L_{CS}(y,u)=\max\Big\{0,\ 1-u_y+\max_{j\ne y}u_j\Big\}.$$
--   Then:
--      - $\sum_yq_yL_{CS}(y,u)\ge1$ for every $u\in\mathbb R^k$;
--      - every constant score vector attains the value $1$;
--      - for every label $t$ and every $\delta>0$, some $u$ has $t$ as its unique maximizer and $\sum_yq_yL_{CS}(y,u)<1+\delta$.
--
--   Thus, when no class has conditional probability above $\frac12$, every label, including any non-Bayes label, is the strict prediction of arbitrarily good minimizers of the Crammer–Singer risk. This is the mechanism behind Theorem 7.
--
--   **Formalization Note.** In item 3, $\max_{j\ne y}\max\{0,1-u_y+u_j\}$ is written as a maximum over all $j$ with the term $j=y$ set to $0$. Since $k\ge2$, this equals $L_{CS}(y,u)$. Labels are `Fin k`; in item 2, labels $1,2,3$ are `0,1,2`.
-- source:
--   Long, Servedio, Consistency versus Realizable H-Consistency for Multiclass Classification, ICML 2013, PMLR 28(3):801-809, https://proceedings.mlr.press/v28/long13.pdf, Section 3 Theorem 7 and Appendix A (source P(x,1)=3/7, P(x,2)=P(x,3)=2/7; Lemma 12; proof of Theorem 7), generalized to k classes with all class probabilities at most 1/2

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem crammer_singer_loss_not_consistent :
    let ψ : ℝ → ℝ → ℝ → ℝ := fun u₁ u₂ u₃ =>
      (3/7) * max (1 - u₁ + max u₂ u₃) 0 + (2/7) * max (1 - u₂ + max u₁ u₃) 0 +
        (2/7) * max (1 - u₃ + max u₁ u₂) 0
    let p : Fin 3 → ℝ := ![3/7, 2/7, 2/7]
    -- Lemma 12
    ((∀ u₁ u₂ u₃, 1 ≤ ψ u₁ u₂ u₃) ∧ ψ 1 1 1 = 1) ∧
    -- Theorem 7
    (∀ δ > 0, ψ 1 1 (1 + δ/2) < 1 + δ ∧ (1 : ℝ) < 1 + δ/2 ∧
      (∀ t, 1 - p 0 ≤ 1 - p t) ∧ 1 - p 2 = (1 - p 0) + 1/7) ∧
    -- generalization to k labels with all class probabilities ≤ 1/2
    (∀ (k : ℕ) (hk : 2 ≤ k) (q : Fin k → ℝ), (∀ y, 0 ≤ q y) → ∑ y, q y = 1 →
      (∀ y, q y ≤ 1/2) →
      let L : Fin k → (Fin k → ℝ) → ℝ := fun y u =>
        univ.sup' (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
          (fun j => if j = y then 0 else max 0 (1 - u y + u j))
      (∀ u, 1 ≤ ∑ y, q y * L y u) ∧ (∀ c : ℝ, ∑ y, q y * L y (fun _ => c) = 1) ∧
      ∀ t : Fin k, ∀ δ > 0, ∃ u : Fin k → ℝ, (∀ j, j ≠ t → u j < u t) ∧
        ∑ y, q y * L y u < 1 + δ) := by sorry

end FoundationsML.MultiClass
