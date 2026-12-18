-- Prove2me | solution 1 for ShortPathDequant.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:57:03.831408+00:00
-- url     : https://prove2.me/submissions/fd795307-946c-45f8-b1dc-92245a60f681

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog
import Theorems.hex_36.hex_30.Thm_ShortPathDequant_lemma_5_2
import Theorems.hex_28.hex_8f.Thm_ShortPathDequant_lemma_5_3

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology
/-- **Theorem 3.3** (Successful-set bound in the correlated-pair regime), arXiv:2604.12131v1,
pp. 14–15 (PDF 16–17).

Fix `k ≥ 1` and `η ∈ (0, 1)`. There are `g = o(n)` (depending only on `k, η`) and `n₀` such that
for all `n ≥ n₀`, every homogeneous degree-`k` objective `H ≢ 0` on `{−1, 1}^n` and every optimum
`x*`, the set `S^ns_η` satisfies:
1. `S^ns_η ⊆ T_η`;
2. every `x ∈ S^ns_η` has `d_H(x, x*) ≤ r^ns_η`; in particular `B(x, r^ns_η)` contains an optimum;
3. `|S^ns_η| ≥ 2^{κ^ns_η n − g(n)}` with `κ^ns_η = h(q_η)`;
4. `|B(x, r^ns_η)| ≤ 2^{κ^ns_η n + g(n)}` for every `x ∈ {−1, 1}^n`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ g : ℕ → ℝ, IsLittleON g ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ P : HomogPoly n k,
      (∃ x, P.eval x ≠ 0) → ∀ xstar : Cube n, P.eval xstar = Hmin P.eval →
        nsSuccessfulSet k P.eval η xstar ⊆ thresholdSet P.eval η ∧
        (∀ x ∈ nsSuccessfulSet k P.eval η xstar,
          hammingDist x xstar ≤ rNs k n η ∧
            ∃ y ∈ ball x (rNs k n η), P.eval y = Hmin P.eval) ∧
        (2 : ℝ) ^ (h (qEta k η) * n - g n) ≤ (nsSuccessfulSet k P.eval η xstar).card ∧
        ∀ x : Cube n, ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ (h (qEta k η) * n + g n) := by
  classical
  obtain ⟨g2, hg2, n2, h52⟩ := lemma_5_2 k hk η hη0 hη1
  obtain ⟨g3, hg3, n3, h53⟩ := lemma_5_3 k hk η hη0 hη1
  refine ⟨fun n => |g2 n| + |g3 n|, ?_, max (max n2 n3) 1, ?_⟩
  · unfold IsLittleON at hg2 hg3 ⊢
    have ha : ∀ g : ℕ → ℝ, Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n : ℕ => |g n| / (n : ℝ)) atTop (𝓝 0) := by
      intro g hg
      have h := hg.abs
      simp only [abs_zero] at h
      refine h.congr fun n => ?_
      rw [abs_div, Nat.abs_cast]
    have h := (ha g2 hg2).add (ha g3 hg3)
    simp only [add_zero] at h
    refine h.congr fun n => ?_
    rw [add_div]
  intro n hn P hP xstar hxstar
  have hn2 : n2 ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn3 : n3 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `S ⊆ T_η`
    intro x hx
    simp only [nsSuccessfulSet, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨t, ⟨_, ht⟩, rfl⟩ := hx
    simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht
  · -- distance to the optimum
    intro x hx
    simp only [nsSuccessfulSet, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨t, ⟨hts, _⟩, rfl⟩ := hx
    have hdist : hammingDist (odot xstar t) xstar = wt t := by
      unfold hammingDist wt
      congr 1
      apply Finset.filter_congr
      intro i _
      simp only [odot]
      cases xstar i <;> cases t i <;> simp
    have hts' : |(wt t : ℝ) - qEtaN k n η * n| ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      (Finset.mem_filter.mp hts).2
    have hqn : qEtaN k n η ≤ qEta k η := by
      unfold qEtaN qEta
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have h1 : (1 - η) ^ ((1 : ℝ) / k) ≤ (1 - η + η / n) ^ ((1 : ℝ) / k) :=
        Real.rpow_le_rpow (by linarith) (by have h0 : 0 ≤ η / n := (by positivity); linarith)
          (by positivity)
      linarith
    have hr : hammingDist (odot xstar t) xstar ≤ rNs k n η := by
      rw [hdist]
      unfold rNs
      have h1 : (wt t : ℝ) ≤ qEta k η * n + 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have h2 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        have h3 : qEtaN k n η * n ≤ qEta k η * n :=
          mul_le_mul_of_nonneg_right hqn (Nat.cast_nonneg n)
        have h4 := (abs_le.mp hts').2
        linarith
      exact_mod_cast le_trans h1 (Nat.le_ceil _)
    refine ⟨hr, xstar, ?_, hxstar⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr
  · exact h52 n hn2 P hP xstar hxstar |>.trans' (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [le_abs_self (g2 n), abs_nonneg (g3 n)]))
  · intro x
    exact (h53 n hn3 x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [le_abs_self (g3 n), abs_nonneg (g2 n)]))
