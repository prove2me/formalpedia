-- Prove2me | solution 1 for GlobalTheory.BK.OrbitBound.four_mp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:57:15.039708+00:00
-- url     : https://prove2.me/submissions/3ce11fe0-7f63-42fa-9869-578b23fa47bc

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_BK_OrbitBound_mp_pos
import Theorems.hex_23.hex_72.Thm_GlobalTheory_BK_OrbitBound_pow_mp_mul
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_BK_OrbitBound_mp_sub_dvd
import Theorems.hex_77.hex_18.Thm_GlobalTheory_BK_OrbitBound_mp_sub_pow_dvd
import Theorems.hex_b4.hex_c2.Thm_GlobalTheory_BK_OrbitBound_isUnit_u
import Theorems.hex_ee.hex_fa.Thm_GlobalTheory_BK_OrbitBound_card_orb
import Theorems.hex_34.hex_66.Thm_GlobalTheory_BK_OrbitBound_mem_orb
import Theorems.hex_7d.hex_5e.Thm_GlobalTheory_BK_OrbitBound_orb_subset
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu
namespace GlobalTheory.BK.OrbitBound
theorem _root_.solution (Sig : Finset (ZMod e)) (N : ℕ) (hcl : ∀ c ∈ Sig, u * c ∈ Sig) (h0 : (0 : ZMod e) ∈ Sig)
    (hN : Sig.card ≤ N) (h2 : 2 ≤ N) {x y : ZMod e} (hx : x ∈ Sig) (hy : y ∈ Sig) :
    4 * minimalPeriod (fun z => u * z) (x - y) ≤ N ^ 2 := by
  classical
  by_cases hyo : y ∈ orb u x
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hyo
    have hle := Nat.le_of_dvd (mp_pos u ha hu x) (mp_sub_pow_dvd u ha hu x k)
    by_cases hx0 : x = 0
    · have h1 : minimalPeriod (fun y => u * y) x = 1 :=
        minimalPeriod_eq_one_iff_isFixedPt.2 (by simp [IsFixedPt, hx0])
      nlinarith
    · have hn0 : (0 : ZMod e) ∉ orb u x := by
        intro h
        obtain ⟨j, -, hj⟩ := mem_image.1 h
        exact hx0 (((isUnit_u u ha hu).pow j).mul_right_eq_zero.1 hj)
      have hsub : insert 0 (orb u x) ⊆ Sig := insert_subset h0 (orb_subset u hcl hx)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hn0, card_orb u ha hu] at hc
      nlinarith
  · have hdisj : Disjoint (orb u x) (orb u y) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz1
      obtain ⟨j, hj, hji⟩ := mem_image.1 hz2
      apply hyo
      have hy' : y = u ^ (minimalPeriod (fun z => u * z) y - j + i) * x := by
        rw [pow_add, mul_assoc, ← hji, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (le_of_lt (mem_range.1 hj)), pow_mp_mul u ha hu y]
      rw [hy']
      exact mem_orb u ha hu x _
    have hsub : orb u x ∪ orb u y ⊆ Sig := union_subset (orb_subset u hcl hx) (orb_subset u hcl hy)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_orb u ha hu, card_orb u ha hu] at hc
    have hle := Nat.le_of_dvd (Nat.mul_pos (mp_pos u ha hu x) (mp_pos u ha hu y)) (mp_sub_dvd u ha hu x y)
    set m1 := minimalPeriod (fun z => u * z) x
    set m2 := minimalPeriod (fun z => u * z) y
    have h4 : 4 * (m1 * m2) ≤ (m1 + m2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m1 : ℤ) - m2)]
    have h5 : (m1 + m2) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (hc.trans hN) 2
    omega
end GlobalTheory.BK.OrbitBound
