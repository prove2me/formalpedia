-- Prove2me | solution 1 for PositivityTheory.RgJS.HomogeneousSumBound.summable_poly_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:35:04.990445+00:00
-- url     : https://prove2.me/submissions/a7b7cbc6-8de1-4b9a-b1e3-2f497829a4ec

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.HomogeneousSumBound
namespace PositivityTheory.RgJS.HomogeneousSumBound
theorem _root_.solution (c N : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun k : ℕ => ((k + c + 1 : ℕ) : ℝ) ^ N * r ^ k := by
  have h1 : Summable fun k : ℕ => ((k : ℝ) ^ N * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one N (by rw [Real.norm_of_nonneg hr0]; exact hr)
  have h2 : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 hr
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((h1.add h2).mul_left ((2 * ((c : ℝ) + 1)) ^ N))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : ((k + c + 1 : ℕ) : ℝ) ≤ 2 * ((c : ℝ) + 1) * max (k : ℝ) 1 := by
    push_cast
    rcases le_total (k : ℝ) 1 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have e2 : max (k : ℝ) 1 ^ N ≤ (k : ℝ) ^ N + 1 := by
    rcases le_total (k : ℝ) 1 with h | h
    · rw [max_eq_right h, one_pow]; linarith [pow_nonneg hk N]
    · rw [max_eq_left h]; linarith
  calc ((k + c + 1 : ℕ) : ℝ) ^ N * r ^ k ≤ (2 * ((c : ℝ) + 1) * max (k : ℝ) 1) ^ N * r ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e1 N) (by positivity)
    _ = (2 * ((c : ℝ) + 1)) ^ N * (max (k : ℝ) 1 ^ N * r ^ k) := by rw [mul_pow]; ring
    _ ≤ (2 * ((c : ℝ) + 1)) ^ N * ((k : ℝ) ^ N * r ^ k + r ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [pow_nonneg hr0 k]
end PositivityTheory.RgJS.HomogeneousSumBound
