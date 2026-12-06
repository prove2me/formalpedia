-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_theta_approx_of_phi_iterate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:02.222911+00:00
-- url     : https://prove2.me/submissions/3d246c8a-df77-48c0-adce-2fdaa0dbca10

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Theorems.hex_e7.hex_b1.Thm_GroundTheory_PAdicHodge_ACris_exists_theta_eq_sum_of_phi_iterate
import Theorems.hex_b7.hex_0e.Thm_GroundTheory_PAdicHodge_eventually_approx_pow
import Theorems.hex_f5.hex_08.Thm_GroundTheory_PAdicHodge_norm_natCast_p_lt_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
theorem solution {y : ACris ℂ_[p] p} {N : ℕ} (hN : 1 ≤ N)
    (hy : (phi ℂ_[p] p)^[N] y = y) (m : ℕ) :
    ∃ u ∈ unramifiedClosure p,
      ‖((theta ℂ_[p] p y : normInteger ℂ_[p]) : ℂ_[p]) - (u : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, zero_mem _, ?_⟩
    simpa using mem_normInteger.1 (theta ℂ_[p] p y).2
  obtain ⟨c, hc⟩ := exists_theta_eq_sum_of_phi_iterate hN hy hm
  have hc1 : ∀ i, ‖(c i : ℂ_[p])‖ ≤ 1 := fun i => mem_normInteger.1 (c i).2
  choose Kf hK using fun i => eventually_approx_pow (hc1 i) m
  set J := ∑ i ∈ Finset.range m, Kf i
  have hJ : ∀ i ∈ Finset.range m, Kf i ≤ N * J := fun i hi =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans (Nat.le_mul_of_pos_left J hN)
  choose! u hu hclose using fun i (hi : i ∈ Finset.range m) => hK i (N * J) (hJ i hi)
  obtain ⟨e, he⟩ := hc J
  refine ⟨∑ i ∈ Finset.range m, (p : PadicAlgCl p) ^ i * u i,
    sum_mem fun i hi => mul_mem (pow_mem (natCast_mem _ p) i) (hu i hi), ?_⟩
  have hp1 : ‖(p : ℂ_[p])‖ ≤ 1 := norm_natCast_p_lt_one.le
  have hcoe : ((∑ i ∈ Finset.range m, (p : PadicAlgCl p) ^ i * u i : PadicAlgCl p) : ℂ_[p]) =
      ∑ i ∈ Finset.range m, (p : ℂ_[p]) ^ i * (u i : ℂ_[p]) := by
    simp only [PadicComplex.coe_eq, map_sum, map_mul, map_pow, map_natCast]
  rw [he, hcoe]
  have hdiff : ∑ i ∈ Finset.range m, (p : ℂ_[p]) ^ i * (c i : ℂ_[p]) ^ p ^ (N * J) +
      (p : ℂ_[p]) ^ m * (e : ℂ_[p]) - ∑ i ∈ Finset.range m, (p : ℂ_[p]) ^ i * (u i : ℂ_[p]) =
      ∑ i ∈ Finset.range m, (p : ℂ_[p]) ^ i * ((c i : ℂ_[p]) ^ p ^ (N * J) - (u i : ℂ_[p])) +
        (p : ℂ_[p]) ^ m * (e : ℂ_[p]) := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp1)).trans
      (hclose i hi)
  · rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (mem_normInteger.1 e.2)
