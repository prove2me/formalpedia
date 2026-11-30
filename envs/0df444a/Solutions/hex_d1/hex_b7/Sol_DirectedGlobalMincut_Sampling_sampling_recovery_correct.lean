-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.sampling_recovery_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:04:29.423288+00:00
-- url     : https://prove2.me/submissions/f6f8e236-107b-4308-a662-d896169c1cbf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_cf.hex_a9.Thm_DirectedGlobalMincut_Sampling_amplified_one_respecting

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e)
    (U : Finset (Fin n)) (hU : IsRootedCut r U) (hUk : ∑ e ∈ G.enteringArcs U, w e = k)
    (L : ℝ) (hL0 : 0 < L) (hLk : L ≤ k) (hkL : (k : ℝ) < 4 / 3 * L)
    (t : ℕ) (ht : 16 * n ≤ 2 ^ t) (R : ℕ) (rec : Finset (Fin m) → Finset (Fin n))
    (hrec1 : ∀ T, IsTree G r T → IsRootedCut r (rec T))
    (hrec2 : ∀ T, IsTree G r T →
      (∃ V, IsRootedMinimum G (fun e => (w e : ℝ)) r V ∧ OneRespects G T V) →
      IsRootedMinimum G (fun e => (w e : ℝ)) r (rec T)) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T ∈ μ.support, IsTree G r T) ∧
      ∑ x : Fin R → Finset (Fin m), (∏ i, (μ (x i)).toReal) *
        (if ∀ i0, (∀ i, cutWeight G (fun e => (w e : ℝ)) (rec (x i0)) ≤
            cutWeight G (fun e => (w e : ℝ)) (rec (x i))) →
            IsRootedMinimum G (fun e => (w e : ℝ)) r (rec (x i0)) then 0 else 1) ≤
        (1 / 2) ^ R := by
  obtain ⟨μ, hsupp, hbound⟩ := amplified_one_respecting G r w k hk hcut L hL0 hLk t ht R
  have hUw : ∑ e ∈ G.enteringArcs U, (w e : ℝ) < 4 / 3 * L := by
    have : ∑ e ∈ G.enteringArcs U, (w e : ℝ) = (k : ℝ) := by rw [← hUk]; push_cast; rfl
    rw [this]; exact hkL
  have hUmin : IsRootedMinimum G (fun e => (w e : ℝ)) r U := by
    refine ⟨hU, fun V hV => ?_⟩
    unfold cutWeight
    have h1 : ∑ e ∈ G.enteringArcs U, (w e : ℝ) = (k : ℝ) := by rw [← hUk]; push_cast; rfl
    have h2 : (k : ℝ) ≤ ∑ e ∈ G.enteringArcs V, (w e : ℝ) := by
      have := hcut V hV; exact_mod_cast this
    rw [h1]; exact h2
  refine ⟨μ, hsupp, le_trans ?_ (hbound U hU hUw)⟩
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : (∏ i, (μ (x i)).toReal) = 0
  · rw [hp, zero_mul, zero_mul]
  have htree : ∀ i, IsTree G r (x i) := by
    intro i
    apply hsupp
    rw [PMF.mem_support_iff]
    intro h0
    apply hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; rfl)
  have hnn : 0 ≤ ∏ i, (μ (x i)).toReal := Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg)
  apply mul_le_mul_of_nonneg_left _ hnn
  by_cases hgood : ∀ i0, (∀ i, cutWeight G (fun e => (w e : ℝ)) (rec (x i0)) ≤
            cutWeight G (fun e => (w e : ℝ)) (rec (x i))) →
            IsRootedMinimum G (fun e => (w e : ℝ)) r (rec (x i0))
  · rw [if_pos hgood]; split_ifs <;> norm_num
  · rw [if_neg hgood, if_pos]
    intro i hi
    apply hgood
    intro i0 hi0
    have hm := hrec2 (x i) (htree i) ⟨U, hUmin, hi⟩
    exact ⟨hrec1 (x i0) (htree i0), fun V hV => (hi0 i).trans (hm.2 V hV)⟩
