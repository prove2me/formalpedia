-- Prove2me | solution 1 for ProperEqExtensive.Sec21.seqPoly_eq_hull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:33:45.699701+00:00
-- url     : https://prove2.me/submissions/a6d3571c-dfdf-4a5c-87cb-ce5ea474f78a

import Mathlib
import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass
import Theorems.hex_72.hex_f4.Thm_ProperEqExtensive_Sec4_behav_realization
import Theorems.hex_bd.hex_7b.Thm_ProperEqExtensive_T57_lemma_4_1_exists

namespace ProperEqExtensive.Sec21

open ProperEqExtensive Filter Topology Classical

lemma seqPoly_convex (T : TFDP) : Convex ℝ T.seqPoly := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, fun j => ?_, fun σ => ?_⟩
  · simp [hx.1, hy.1, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1 j, hy.2.1 j]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2.2 σ)) (mul_nonneg hb (hy.2.2 σ))

lemma pure_sub (T : TFDP) : (↑T.pure : Set (Fin T.m → ℝ)) ⊆ T.seqPoly := by
  intro s hs
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
  exact (Finset.mem_filter.mp hb).2

theorem seqPoly_eq_hull' (T : TFDP) :
    T.seqPoly = convexHull ℝ (↑T.pure : Set (Fin T.m → ℝ)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨x0, hx0, -⟩ := T57.lemma_4_1_exists T 0 (1 / 2) (by norm_num) (by norm_num)
    have hx0s : x0 ∈ T.seqPoly := hx0.1
    have hx0p : ∀ σ, 0 < x0 σ := hx0.2.1
    have hclosed : IsClosed (convexHull ℝ (↑T.pure : Set (Fin T.m → ℝ))) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) T.pure.finite_toSet).isClosed
    have hmem : ∀ t : ℝ, 0 < t → t < 1 →
        (1 - t) • x + t • x0 ∈ convexHull ℝ (↑T.pure : Set (Fin T.m → ℝ)) := by
      intro t ht0 ht1
      set z := (1 - t) • x + t • x0
      have hz : z ∈ T.seqPoly := seqPoly_convex T hx hx0s (by linarith) ht0.le (by ring)
      have hzp : ∀ σ, 0 < z σ := fun σ => by
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := mul_pos ht0 (hx0p σ)
        have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) (hx.2.2 σ)
        linarith
      obtain ⟨hpos, hsum, -, hmean⟩ := Sec4.behav_realization T z hz hzp
      rw [← hmean]
      exact (convex_convexHull ℝ _).sum_mem (fun s hs => (hpos s hs).le) hsum
        (fun s hs => subset_convexHull ℝ _ hs)
    have hlim : Tendsto (fun t : ℝ => (1 - t) • x + t • x0) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => (1 - t) • x + t • x0) := by fun_prop
      have := hc.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    apply hclosed.mem_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact hmem t ht.1 ht.2
  · exact convexHull_min (pure_sub T) (seqPoly_convex T)

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (T : TFDP) :
    T.seqPoly = convexHull ℝ (↑T.pure : Set (Fin T.m → ℝ)) :=
  ProperEqExtensive.Sec21.seqPoly_eq_hull' T
