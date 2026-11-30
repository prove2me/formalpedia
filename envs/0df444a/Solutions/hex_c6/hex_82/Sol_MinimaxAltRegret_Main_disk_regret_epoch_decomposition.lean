-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_regret_epoch_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:30:19.727808+00:00
-- url     : https://prove2.me/submissions/3555af04-aab8-4469-b419-a4a3969032ed

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.HDecomp
open MinimaxAltRegret.Main

lemma start_succ (k : ℕ) : diskStart (k+1) = diskStart k + diskLen k + 1 := by
  simp [diskStart, Finset.sum_range_succ]; ring

lemma start_strictMono : StrictMono diskStart :=
  strictMono_nat_of_lt_succ (fun k => by rw [start_succ]; omega)

lemma le_start (k : ℕ) : k ≤ diskStart k := start_strictMono.le_apply

lemma epochOf_eq (k i : ℕ) (hi : i ≤ diskLen k) : diskEpochOf (diskStart k + i) = k := by
  unfold diskEpochOf
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by have := le_start k; omega, fun _ => by omega, ?_⟩
  intro n hn _ hle
  have h1 : diskStart (k+1) ≤ diskStart n := start_strictMono.monotone (by omega)
  rw [start_succ] at h1
  omega

lemma epochOf_ge (J t : ℕ) (h : diskStart J ≤ t) : J ≤ diskEpochOf t := by
  unfold diskEpochOf
  exact Nat.le_findGreatest (le_trans (le_start J) h) h

end MinimaxAltRegret.Main.HDecomp

open MinimaxAltRegret.Main MinimaxAltRegret.Main.HDecomp in
theorem solution (T J : ℕ) (hJ : diskStart J ≤ T) (β : ℕ → Bool)
    (x : ℕ → Point 2) (v : Point 2) :
    ∑ t ∈ Finset.range T, (diskLoss J β t (x t) + diskLoss J β t (x (t+1)) - 2 * diskLoss J β t v) =
      ∑ k ∈ Finset.range J, (diskEpochPlay J β k x - diskEpochCost J β k v) := by
  set g : ℕ → ℝ := fun t =>
    diskLoss J β t (x t) + diskLoss J β t (x (t+1)) - 2 * diskLoss J β t v with hg
  have hzero : ∀ t, ¬ (diskEpochOf t < J ∧ t < diskStart (diskEpochOf t) + diskLen (diskEpochOf t)) →
      g t = 0 := by
    intro t ht
    simp only [hg, diskLoss, if_neg ht]; simp
  have hind : ∀ n ≤ J, ∑ t ∈ Finset.range (diskStart n), g t =
      ∑ k ∈ Finset.range n, (diskEpochPlay J β k x - diskEpochCost J β k v) := by
    intro n
    induction n with
    | zero => intro _; simp [diskStart]
    | succ n ih =>
      intro hn
      rw [start_succ, add_assoc, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ,
        Finset.sum_range_succ (fun k => diskEpochPlay J β k x - diskEpochCost J β k v)]
      have hsep : g (diskStart n + diskLen n) = 0 := by
        apply hzero
        rw [epochOf_eq n _ le_rfl]; omega
      rw [hsep, add_zero]
      congr 1
      simp only [hg, diskEpochPlay, diskEpochCost, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hT : T = diskStart J + (T - diskStart J) := by omega
  rw [hT, Finset.sum_range_add, hind J le_rfl]
  have : ∑ i ∈ Finset.range (T - diskStart J), g (diskStart J + i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply hzero
    have := epochOf_ge J (diskStart J + i) (by omega)
    omega
  rw [this, add_zero]
