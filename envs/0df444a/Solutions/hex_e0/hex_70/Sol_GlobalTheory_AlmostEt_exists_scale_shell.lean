-- Prove2me | solution 1 for GlobalTheory.AlmostEt.exists_scale_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:13.757372+00:00
-- url     : https://prove2.me/submissions/4da4c833-eb57-4879-8e32-5f80901b8086

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShell
import Theorems.hex_89.hex_99.Thm_GlobalTheory_AlmostEt_approxRoot_exists_root_of_p

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L]
namespace GlobalTheory.AlmostEt
theorem _root_.solution (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ) (hp : p.Prime)
    (F : Subfield L) (hA : ApproxRoot p v F) (hp0 : 0 < v (p : L)) (hp1 : v (p : L) < 1)
    (r : ℝ≥0) (hr : r < 1) (x : L) (hx : x ≠ 0) :
    ∃ d ∈ F, d ≠ 0 ∧ r < v (x * d ^ p) ∧ v (x * d ^ p) ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pow_pos hp0 p) hr
  obtain ⟨π, hπ, hv⟩ := approxRoot_exists_root_of_p hp hA hp0 n
  set s := v π with hs
  set t := s ^ p with ht
  have hrt : r < t := by
    by_contra h
    push_neg at h
    have h1 : t ^ (p ^ n) ≤ r ^ (p ^ n) := pow_le_pow_left₀ (by positivity) h _
    have h2 : r ^ (p ^ n) ≤ r ^ n :=
      pow_le_pow_of_le_one (by positivity) hr.le (Nat.lt_pow_self hp.one_lt).le
    have h3 : t ^ (p ^ n) = v (p : L) ^ p := by rw [ht, ← pow_mul, mul_comm, pow_mul, hv]
    exact absurd (lt_of_le_of_lt (h3 ▸ h1.trans h2) hn) (lt_irrefl _)
  have hs1 : s < 1 := by
    by_contra h
    push_neg at h
    have := one_le_pow₀ (n := p ^ n) h
    rw [hv] at this
    exact absurd hp1 (not_lt.mpr this)
  have ht1 : t < 1 := pow_lt_one₀ (by positivity) hs1 hp.ne_zero
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) hrt
  have hπ0 : π ≠ 0 := by
    rintro rfl
    have h0 : s = 0 := by rw [hs, map_zero]
    rw [ht, h0, zero_pow hp.ne_zero] at ht0
    exact lt_irrefl _ ht0
  have hvx : 0 < v x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hvx ((one_lt_inv₀ ht0).mpr ht1)
  refine ⟨π ^ (m + 1), zpow_mem hπ _, zpow_ne_zero _ hπ0, ?_⟩
  have hval : v (x * (π ^ (m + 1)) ^ p) = v x * t ^ (m + 1) := by
    rw [map_mul, map_pow, map_zpow₀, ← hs, ht, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, mul_comm (m + 1)]
  rw [hval]
  have htne : t ≠ 0 := ht0.ne'
  constructor
  · have e : t⁻¹ ^ m * t ^ (m + 1) = t := by
      rw [inv_zpow, zpow_add_one₀ htne, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ htne), one_mul]
    calc r < t := hrt
      _ = t⁻¹ ^ m * t ^ (m + 1) := e.symm
      _ < v x * t ^ (m + 1) := mul_lt_mul_of_pos_right hm1 (zpow_pos ht0 _)
  · have e : t⁻¹ ^ (m + 1) * t ^ (m + 1) = 1 := by
      rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ htne)]
    calc v x * t ^ (m + 1) ≤ t⁻¹ ^ (m + 1) * t ^ (m + 1) := mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = 1 := e
end GlobalTheory.AlmostEt
