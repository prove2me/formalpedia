-- Prove2me | Theorems.hex_32.hex_8c.Thm_LefebvreVariations_gw_extinction_iff_mean_le_one
-- name    : LefebvreVariations.gw_extinction_iff_mean_le_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:48:49.546798+00:00
-- url     : https://prove2.me/theorems/328c8b04-a500-46ee-9a06-22b776e17f9b
-- title:
--   Lefebvre's variations, No. 334 — on a theme by Galton and Watson: a non-degenerate Galton-Watson process dies out almost surely exactly when its mean offspring is at most one
-- statement:
--   Let $(p_k)_{k\ge0}$ be a probability distribution on $\mathbb N$ with $p_1<1$ and finite mean $m=\sum_k k\,p_k<\infty$, and let $(Z_n)_{n\ge0}$ be the Galton–Watson process with offspring law $p$, $Z_0=1$, $Z_{n+1}=\sum_{i=0}^{Z_n-1}\xi_{n,i}$, with the $\xi_{n,i}$ independent of law $p$. Then
--   $$
--   \mathbb P(Z_n=0\ \text{for some } n\ge0)=1\iff m\le 1 .
--   $$
--
--   This is the dichotomy of branching-process theory: critical and subcritical populations die out almost surely, supercritical ones survive with positive probability. The hypothesis $p_1<1$ only excludes the degenerate process in which every individual has exactly one child (then $Z_n=1$ for all $n$, so the extinction probability is $0$ although $m=1$). It is the second of the two conclusions of the Galton–Watson extinction criterion; the characterisation of the extinction probability as the least fixed point of the generating function is not part of this statement.
--
--   **Formalization Note** The offspring law is `p : PMF ℕ`; the numbers `ξ n i` are measurable, independent over `(n, i) ∈ ℕ × ℕ`, each with law `p`; `Z 0 = 1` and `Z (n+1) = ∑_{i < Z n} ξ n i`. The mean `∑' k, (k : ENNReal) * p k` is assumed finite and the conclusion compares it with `1` in `ENNReal`. The left side is `P.real {ω | ∃ n, Z n ω = 0} = 1`.
--
--   **Why this is a variation.** This varies GaltonWatson.extinction_criterion on the platform. It keeps only the second conjunct, that extinction is almost sure if and only if the mean is at most 1 (with p_1<1 and finite mean); the parent also asserts that the extinction probability is the smallest root of f(s)=s in [0,1], which is omitted here. The statement is the textbook dichotomy (Athreya-Ney, Grimmett-Stirzaker, cited from memory) and its non-degenerate form was read on Wikipedia.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Athreya and Ney, Branching Processes, Springer 1972, Chapter I, Section 5, Theorem 1; Grimmett and Stirzaker, Probability and Random Processes, Theorem 5.4.5; Durrett, Probability: Theory and Examples, Section 4.3 (all three cited from memory, theorem numbers not checked). The references are those of the platform's parent statement GaltonWatson.extinction_criterion.

import Mathlib

open MeasureTheory ProbabilityTheory

namespace LefebvreVariations

/-- Second conjunct of the Galton–Watson extinction criterion: for a non-degenerate offspring law
(`p 1 < 1`) with finite mean, extinction is certain exactly when the mean offspring number is at
most `1`. -/
theorem gw_extinction_iff_mean_le_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (hp1 : p 1 < 1) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    P.real {ω | ∃ n, Z n ω = 0} = 1 ↔ ∑' k : ℕ, (k : ENNReal) * p k ≤ 1 := by
  sorry

end LefebvreVariations
