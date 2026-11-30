-- Prove2me | solution 1 for GlobalTheory.K5.QRoot.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:43:41.669195+00:00
-- url     : https://prove2.me/submissions/e3ea709d-0cdb-4594-911c-c4c913eec8c7

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Theorems.hex_8c.hex_70.Thm_GlobalTheory_K5_QRoot_vL_coeff
import Theorems.hex_80.hex_fe.Thm_GlobalTheory_K5_QRoot_vL_coeff_of_not_dvd
import Theorems.hex_4a.hex_17.Thm_GlobalTheory_K5_QRoot_coeff_mul_qj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
namespace GlobalTheory.K5.QRoot
theorem _root_.solution (a : Lau p) :
    a = ∑ j ∈ Finset.range (p ^ n), vL p n (dL p n j a) * HahnSeries.single (j : ℤ) (1 : ℤ_[p]) := by
  ext r
  rw [HahnSeries.coeff_sum]
  simp only [coeff_mul_qj]
  have hN := pn_pos p n
  set j0 : ℕ := (r % ((p : ℤ) ^ n)).toNat with hj0
  have hj0' : (j0 : ℤ) = r % ((p : ℤ) ^ n) := Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
  have hj0N : j0 < p ^ n := by
    have := Int.emod_lt_of_pos r hN
    have h' : (j0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast h'
  rw [Finset.sum_eq_single j0]
  · have : r - (j0 : ℤ) = (p : ℤ) ^ n * (r / (p : ℤ) ^ n) := by
      rw [hj0', Int.emod_def]; ring
    rw [this, vL_coeff, dL_coeff, ← this]; ring_nf
  · intro j hj hne
    apply vL_coeff_of_not_dvd
    rintro ⟨m, hm⟩
    apply hne
    have hjN : (j : ℤ) < (p : ℤ) ^ n := by exact_mod_cast (Finset.mem_range.1 hj)
    have hr : r = (j : ℤ) + (p : ℤ) ^ n * m := by linarith
    have : r % ((p : ℤ) ^ n) = (j : ℤ) := by
      rw [hr, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hjN]
    omega
  · intro h; exact absurd (Finset.mem_range.2 hj0N) h
end GlobalTheory.K5.QRoot
