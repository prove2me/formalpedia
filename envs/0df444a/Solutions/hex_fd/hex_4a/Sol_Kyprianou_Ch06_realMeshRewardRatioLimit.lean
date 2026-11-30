-- Prove2me | solution 1 for Kyprianou.Ch06.realMeshRewardRatioLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:36:04.51744+00:00
-- url     : https://prove2.me/submissions/5142042b-6dac-4f41-9c42-88f1b863930f

import Theorems.hex_ad.hex_16.Thm_Kyprianou_Ch06_exponentialMeshExponentRatioLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring
open Filter Set
open scoped Topology
set_option autoImplicit false

/-- A killed geometric mesh with convergent terminal reward has the ratio of exponents. -/
theorem solution (a b m : ℝ) (hb : 0 < b)
    (U V : ℝ → ℕ → ℝ)
    (hU : ∀ h : ℝ, 0 < h → ∀ n : ℕ, U h n = Real.exp (-h*b)^n)
    (hV : ∀ h : ℝ, 0 < h → ∀ n : ℕ, V h n = Real.exp (-h*a)*Real.exp (-h*b)^n)
    (hlim : Tendsto (fun h => ∑' n : ℕ, (U h n - V h n))
      (nhdsWithin 0 (Ioi 0)) (nhds m)) : b*m = a := by
  have hsum (h : ℝ) (hh : 0 < h) :
      (∑' n : ℕ, (U h n - V h n)) =
        (1-Real.exp (-h*a))/(1-Real.exp (-h*b)) := by
    have hr : Real.exp (-h*b) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) hb)
    have he : (fun n : ℕ => U h n-V h n) =
        fun n : ℕ => (1-Real.exp (-h*a))*Real.exp (-h*b)^n := by
      funext n
      rw [hU h hh n,hV h hh n]
      ring
    rw [he,tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hr,div_eq_mul_inv]
  have hrat := Kyprianou.Ch06.exponentialMeshExponentRatioLimit a b hb
  have he : (fun h => ∑' n : ℕ, (U h n - V h n)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun h => (1-Real.exp (-h*a))/(1-Real.exp (-h*b)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hsum h hh
  have hm := tendsto_nhds_unique ((tendsto_congr' he).mp hlim) hrat
  rw [hm,mul_div_cancel₀ _ hb.ne']
