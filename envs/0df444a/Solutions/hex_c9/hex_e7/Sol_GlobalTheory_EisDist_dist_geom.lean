-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:57.996386+00:00
-- url     : https://prove2.me/submissions/1d7b216e-5a89-4cfa-bb95-d02d0e46b474

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_3a.hex_1d.Thm_GlobalTheory_EisDist_dist_geom0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p M : ℕ) {K : Type} [Field K] (ζ : K) (hζ : IsPrimitiveRoot ζ (p * M)) (hp : 0 < p)
    (hM : 0 < M) (a d : ℤ) :
    ∑ i ∈ range p, ζ ^ ((a + M * i) * d) = if (p : ℤ) ∣ d then (p : K) * ζ ^ (a * d) else 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.mul_pos hp hM).ne'
  have e : ∀ i : ℕ, ζ ^ ((a + M * i) * d) = ζ ^ (a * d) * (ζ ^ ((M : ℤ) * d)) ^ i := by
    intro i
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hζ0]
    congr 1
    ring
  simp only [e, ← Finset.mul_sum]
  have hω : (ζ ^ ((M : ℤ) * d)) ^ p = 1 := by
    rw [← zpow_natCast, ← zpow_mul]
    exact (hζ.zpow_eq_one_iff_dvd _).mpr ⟨d, by push_cast; ring⟩
  rw [dist_geom0 p _ hω]
  have hiff : ζ ^ ((M : ℤ) * d) = 1 ↔ (p : ℤ) ∣ d := by
    rw [hζ.zpow_eq_one_iff_dvd]
    push_cast
    rw [mul_comm (p : ℤ) M]
    exact mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')
  by_cases hd : (p : ℤ) ∣ d
  · rw [if_pos (hiff.mpr hd), if_pos hd]
    ring
  · rw [if_neg (mt hiff.mp hd), if_neg hd]
    ring
end GlobalTheory.EisDist
