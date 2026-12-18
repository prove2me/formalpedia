-- Prove2me | solution 1 for ShapleyFair.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:39:07.378522+00:00
-- url     : https://prove2.me/submissions/bcb8c8fc-cfcb-4d94-914f-edd371c90630

import Theorems.hex_a4.hex_85.Thm_ShapleyFair_lemma_3_2

open ShapleyFair Finset

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : IsConcaveInstance I) (X : Finset (Fin n) → Allocation n m)
    (hX : IsWelfareSelection I X) :
    ∀ i, shapleyValue I i ≤ I.value i (expectedTemporary X i) := by
  intro i
  let p (π : Equiv.Perm (Fin n)) := temporaryBundle X π i
  have valid (π : Equiv.Perm (Fin n)) : p π ∈ bundleCube m := by
    have h := (hX _ (insert_nonempty i (predecessors π i))).1.1 i (mem_insert_self _ _)
    exact ⟨fun e => (h e).1, fun e => (h e).2⟩
  have pointwise (π : Equiv.Perm (Fin n)) : marginalContribution I π i ≤ I.value i (p π) :=
    lemma_3_2 hn I hI (predecessors π i) i (by simp [predecessors]) _
      (hX _ (insert_nonempty _ _))
  let w := fun _ : Equiv.Perm (Fin n) => (1 : ℝ)
  have hw : 0 < ∑ π, w π := sum_pos (fun _ _ => zero_lt_one) univ_nonempty
  have hJ := (hI.2 i).1.le_map_centerMass (w := w) (p := p) (fun _ _ => zero_le_one)
    hw (fun π _ => valid π)
  have hmean : univ.centerMass w p = expectedTemporary X i := by
    ext e
    simp [centerMass, w, p, expectedTemporary, Finset.sum_apply, div_eq_mul_inv, mul_comm]
  rw [hmean] at hJ
  apply le_trans _ hJ
  simpa [shapleyValue, centerMass, w, Function.comp_def, div_eq_mul_inv, mul_comm] using
    (div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun π _ => pointwise π))
      (by positivity : 0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)))
