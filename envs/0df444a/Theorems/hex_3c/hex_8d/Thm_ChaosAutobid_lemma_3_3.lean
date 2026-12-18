-- Prove2me | Theorems.hex_3c.hex_8d.Thm_ChaosAutobid_lemma_3_3
-- name    : ChaosAutobid.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:41.81446+00:00
-- url     : https://prove2.me/theorems/3c8d5dd6-b641-5f76-9117-6b612e845e8f
-- title:
--   Lemma 3.3 (corrected: h nonincreasing) — a finite symmetric instance whose diagonal utilities are uniformly ε-close to h up to a constant
-- statement:
--   **Lemma 3.3** (corrected). Let $h : [1.1, 1.9] \to \mathbb R$ be continuous and nonincreasing on $[1.1, 1.9]$, differentiable almost everywhere with $h' < 0$ almost everywhere. For every $\varepsilon > 0$ there is a finite instance (finitely many autobidders $n \ge 1$, finitely many items, reserve prices allowed, no continuum) that is symmetric ($u_i(m,\dots,m) = u_{i'}(m,\dots,m)$ for all $m > 0$ and all $i, i'$) and a constant $c$ such that $|u_i(m,\dots,m) - (h(m) + c)| \le \varepsilon$ for every autobidder $i$ and every $m \in [1.1, 1.9]$.
--
--   Differences from the source:
--   - correction: h : [1.1, 1.9] → ℝ continuous and differentiable almost everywhere with h′ < 0 → h continuous and nonincreasing on [1.1, 1.9] (`ContinuousOn`, `AntitoneOn`), differentiable almost everywhere with h′ < 0 almost everywhere; reason: false as printed for ε < 0.6 with the Cantor-type h(x) = −x + 2C((x − 1.1)/0.8) (h′ = −1 a.e., h(1.9) − h(1.1) = 1.2): the diagonal utility u_i(m, …, m) of every finite instance is nonincreasing in m above 1 (as the common multiplier m > 1 grows, each price max(r_j, m·v_{i′j}) can only grow, and an item newly sold when m·v_ij reaches its reserve r_j adds v_ij − r_j ≤ 0), so it cannot stay within ε of h + c at two points where h increases by more than 2ε. Excluded cases: exactly the h that are not nonincreasing on [1.1, 1.9]; each fails for small ε by the same argument, while every continuous nonincreasing h is a uniform limit of the nonincreasing step functions that private items with reserves produce
--   - reading: 'k = k(ε) items and n = n(ε) autobidders'; 'the system is symmetric, so that a symmetric initialization produces symmetric multipliers' → ∃ n ≥ 1, k and a finite `Instance n k`; symmetry is the §4.1 definition u_i(m, …, m) = u_{i'}(m, …, m) for m > 0; reason: the paper defines symmetric instances this way on p. 16; the 'so that' clause is its consequence, not an extra condition
--   - encoding: uniformly ε-close to h modulo some additive constant → ∃ c, ∀ i, ∀ m ∈ [1.1, 1.9], |u_i(m, …, m) − (h(m) + c)| ≤ ε; reason: the same condition written out
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Lemma 3.3, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

namespace ChaosAutobid

open MeasureTheory

/-- **Lemma 3.3** (corrected) (arXiv:2602.09118v1, p. 10, PDF 12): let `h : [1.1, 1.9] → ℝ` be
continuous, nonincreasing, differentiable almost everywhere with `h' < 0` almost everywhere. For
every precision `ε > 0` there is a finite instance (finitely many autobidders `n ≥ 1` and items, with
reserve prices, no continuum) such that

* the system is symmetric: `u_i(m, …, m) = u_{i'}(m, …, m)` for every `m > 0` and all `i, i'`;
* for some constant `c`, `|u_i(m, …, m) − (h(m) + c)| ≤ ε` for every autobidder `i` and every
  `m ∈ [1.1, 1.9]`.

**Formalization Note** The page assumes only "continuous and differentiable almost everywhere with
`h' < 0`", under which the lemma is false (a Cantor-type `h` with `h' = −1` a.e. increases overall,
while the diagonal utilities of every finite instance are nonincreasing above `1`); "nonincreasing
on `[1.1, 1.9]`" is the added premise, and it excludes exactly the failing `h`. Only the values of
`h` on `[1.1, 1.9]` matter. -/
theorem lemma_3_3 (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Icc (1.1 : ℝ) 1.9))
    (hmono : AntitoneOn h (Set.Icc (1.1 : ℝ) 1.9))
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc (1.1 : ℝ) 1.9)),
      DifferentiableAt ℝ h x ∧ deriv h x < 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n k : ℕ) (I : Instance n k), 0 < n ∧ I.toSystem.IsSymmetric ∧
      ∃ c : ℝ, ∀ i : Fin n, ∀ m ∈ Set.Icc (1.1 : ℝ) 1.9,
        |I.toSystem.utility (fun _ => m) i - (h m + c)| ≤ ε := by sorry

end ChaosAutobid
