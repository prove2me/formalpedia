-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finite_selected_jump_cells_unique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:44:30.509133+00:00
-- url     : https://prove2.me/submissions/ce4a168d-a98a-4a6f-b47d-1d1bfec3c740

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
open Set Filter
open scoped Topology
noncomputable section

theorem solution (g : ℕ → ℕ → ℝ) (T : ℝ)
    (hg : ∀ m, Monotone (g m))
    (hstart : ∀ m, g m 0 = 0) (hend : ∀ m, g m (m+1) = T)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hwidth : ∀ m i, i ∈ Finset.range (m+1) → g m (i+1)-g m i ≤ δ m)
    (A : Finset ℝ) (hA : ∀ t ∈ A, t ∈ Ioc 0 T) :
    ∀ᶠ m in atTop, ∃ f : ℝ → ℕ,
      (∀ t ∈ A, f t ∈ Finset.range (m+1) ∧ t ∈ Ioc (g m (f t)) (g m (f t+1))) ∧
      Set.InjOn f (A : Set ℝ) := by
  classical
  have hex (m : ℕ) (t : ℝ) (ht : t ∈ A) :
      ∃ i ∈ Finset.range (m+1), t ∈ Ioc (g m i) (g m (i+1)) := by
    have h0 : g m 0 < t := by rw [hstart]; exact (hA t ht).1
    have hN : t ≤ g m (m+1) := by rw [hend]; exact (hA t ht).2
    have haux : ∀ n, t ≤ g m n → ∃ i, i < n ∧ g m i < t ∧ t ≤ g m (i+1) := by
      intro n
      induction n with
      | zero => exact fun h => (not_le_of_gt h0 h).elim
      | succ n ih =>
        intro h
        by_cases hn : t ≤ g m n
        · obtain ⟨i,hi,hl,hr⟩ := ih hn
          exact ⟨i,hi.trans (Nat.lt_succ_self n),hl,hr⟩
        · exact ⟨n,Nat.lt_succ_self n,lt_of_not_ge hn,h⟩
    obtain ⟨i,hi,hl,hr⟩ := haux (m+1) hN
    exact ⟨i,Finset.mem_range.mpr hi,hl,hr⟩
  have hsep : ∀ᶠ m in atTop, ∀ t ∈ A, ∀ u ∈ A,
      t ≠ u → δ m < |t-u| := by
    apply (eventually_all_finset A).mpr
    intro t ht
    apply (eventually_all_finset A).mpr
    intro u hu
    by_cases h : t = u
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hp : 0 < |t-u| := abs_pos.mpr (sub_ne_zero.mpr h)
      exact (hδ.eventually_lt tendsto_const_nhds hp).mono (fun _ hm _ => hm)
  filter_upwards [hsep] with m hm
  let f : ℝ → ℕ := fun t => if ht : t ∈ A then (hex m t ht).choose else 0
  have hf (t : ℝ) (ht : t ∈ A) :
      f t ∈ Finset.range (m+1) ∧ t ∈ Ioc (g m (f t)) (g m (f t+1)) := by
    simpa [f,ht] using (hex m t ht).choose_spec
  refine ⟨f,hf,?_⟩
  intro t ht u hu heq
  by_contra hn
  have hsep' := hm t ht u hu hn
  obtain ⟨hi,hl,hr⟩ := hf t ht
  obtain ⟨_,hul,hur⟩ := hf u hu
  rw [← heq] at hul hur
  have hw := hwidth m (f t) hi
  have habs : |t-u| ≤ δ m := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (not_lt_of_ge habs) hsep'
