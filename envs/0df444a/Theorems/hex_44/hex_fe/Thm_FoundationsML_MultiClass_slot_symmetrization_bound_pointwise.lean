-- Prove2me | Theorems.hex_44.hex_fe.Thm_FoundationsML_MultiClass_slot_symmetrization_bound_pointwise
-- name    : FoundationsML.MultiClass.slot_symmetrization_bound_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:28:16.308529+00:00
-- url     : https://prove2.me/theorems/44fea7fd-0e53-478d-b051-e7f82a4b0688
-- title:
--   McDiarmid + symmetrization with expected Rademacher bound, pointwise-separable parameters
-- statement:
--   Let $D$ be a probability distribution on $X$ and $m\ge1$. Let $\Theta$ be a nonempty parameter set, and for every parameter $p$ and every slot $s\in\{1,\dots,m\}\sqcup\{1',\dots,m'\}$ (the $m$ *sample* slots and the $m$ *ghost* slots) let $\ell_p(s,\cdot):X\to[0,1]$ be a measurable loss; let $e:\Theta\to\mathbb R$ be the population objective. Assume:
--
--   1. (ghost domination) for every $p\in\Theta$ there is $q\in\Theta$ with the same sample-slot losses as $p$ and $e(p)\le \mathbb E_{x\sim D}[\ell_q(i',x)]$ for every ghost slot $i'$;
--   2. (swap invariance) for every $\tau\in\{\pm1\}^m$ and $p\in\Theta$ there is $q\in\Theta$ whose losses are those of $p$ with the slots $i$ and $i'$ exchanged whenever $\tau_i=-1$;
--   3. (pointwise separability) there is a countable $\Theta_0\subseteq\Theta$ such that every $p\in\Theta$ is the limit of a sequence $q_n\in\Theta_0$, pointwise in every loss ($\ell_{q_n}(s,x)\to\ell_p(s,x)$ for all $s,x$) and in the objective ($e(q_n)\to e(p)$);
--   4. (expected complexity) the expected empirical Rademacher complexities of the sample-slot and of the ghost-slot loss classes are at most $B$:
--   $$\mathbb E_{S\sim D^m}\,\mathbb E_\sigma\sup_{p\in\Theta}\frac1m\sum_{i=1}^m\sigma_i\,\ell_p(i,x_i)\le B,\qquad \mathbb E_{S\sim D^m}\,\mathbb E_\sigma\sup_{p\in\Theta}\frac1m\sum_{i=1}^m\sigma_i\,\ell_p(i',x_i)\le B .$$
--
--   Then the uniform deviation $\Phi(S)=\sup_{p\in\Theta}\big(e(p)-\frac1m\sum_{i}\ell_p(i,x_i)\big)$ is measurable, and for every $\delta\in(0,1)$
--
--   $$\Pr_{S\sim D^m}\Big[\Phi(S)\le 2B+\sqrt{\tfrac{\log(1/\delta)}{2m}}\Big]\ \ge\ 1-\delta .$$
--
--   This is the McDiarmid-plus-symmetrization argument of the proof of Theorem 3.3, written for loss families indexed by sample slots. It generalizes `slot_symmetrization_bound_expected` from uniform to pointwise approximation, i.e. to *pointwise measurable* classes in the sense of empirical-process theory, and it applies directly to Theorem 9.2 once the hypothesis family is separable.
--
--   **Formalization Note** A slot-independent family ($\ell_p(s,\cdot)$ not depending on $s$, $q=p$ in 1 and 2) recovers the classical statement of Theorem 3.3 for a separable family.
-- source:
--   M. Mohri, A. Rostamizadeh, A. Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Chapter 3, proof of Theorem 3.3, pp. 30-33 (McDiarmid inequality step, eq. (3.8)-(3.13)); used in the proof of Theorem 9.2, p. 217.

import Mathlib

open MeasureTheory

namespace FoundationsML.MultiClass

theorem slot_symmetrization_bound_pointwise {X P : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (m : ℕ) (hm : 0 < m) (Θ : Set P) (hΘ : Θ.Nonempty)
    (ℓ : P → Fin m ⊕ Fin m → X → ℝ) (e : P → ℝ)
    (hℓb : ∀ p s x, ℓ p s x ∈ Set.Icc (0 : ℝ) 1)
    (hℓm : ∀ p s, Measurable (ℓ p s))
    (h1 : ∀ p ∈ Θ, ∃ q ∈ Θ, (∀ i, ℓ q (Sum.inl i) = ℓ p (Sum.inl i)) ∧
      ∀ i, e p ≤ ∫ x, ℓ q (Sum.inr i) x ∂D)
    (h2 : ∀ τ : Fin m → Bool, ∀ p ∈ Θ, ∃ q ∈ Θ, ∀ i,
      ℓ q (Sum.inl i) = ℓ p (if τ i then Sum.inl i else Sum.inr i) ∧
      ℓ q (Sum.inr i) = ℓ p (if τ i then Sum.inr i else Sum.inl i))
    (Θ0 : Set P) (hΘ0 : Θ0.Countable) (hΘ0s : Θ0 ⊆ Θ)
    (h3 : ∀ p ∈ Θ, ∃ q : ℕ → P, (∀ n, q n ∈ Θ0) ∧
      (∀ s x, Filter.Tendsto (fun n => ℓ (q n) s x) Filter.atTop (nhds (ℓ p s x))) ∧
      Filter.Tendsto (fun n => e (q n)) Filter.atTop (nhds (e p)))
    (B : ℝ)
    (hBl : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inl i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (hBr : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (Sum.inr i) (S i)) '' Θ)
        ∂(Measure.pi (fun _ : Fin m => D)) ≤ B)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Measurable (fun S : Fin m → X =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)) ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' Θ)
        ≤ 2 * B + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
