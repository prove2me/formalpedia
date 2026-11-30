-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.two_arborescence_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:51:51.762393+00:00
-- url     : https://prove2.me/submissions/201521a2-ac4b-4923-9336-c4bd7536a8fc

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_5a.hex_6e.Thm_DirectedGlobalMincut_Sampling_edmonds_weighted_packing

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace TWO

variable {n m : ℕ}

lemma tree_card (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T.card = n - 1 := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have h1 : T.card = (Finset.univ.filter (fun v : Fin n => v ≠ r)).card := by
    apply Finset.card_bij (fun e _ => G.head e)
    · intro e he
      have := A.root_inDeg e (by rw [hA]; exact he)
      rw [hr] at this
      simp [this]
    · intro e1 h1 e2 h2 heq
      have hv : G.head e1 ≠ r := by
        have := A.root_inDeg e1 (by rw [hA]; exact h1); rwa [hr] at this
      obtain ⟨a, _, hu⟩ := A.inDeg_one (G.head e1) (by rw [hV]; exact Finset.mem_univ _)
        (by rw [hr]; exact hv)
      rw [hA] at hu
      exact (hu e1 ⟨h1, rfl⟩).trans (hu e2 ⟨h2, heq.symm⟩).symm
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨a, ⟨ha, hah⟩, _⟩ := A.inDeg_one v (by rw [hV]; exact Finset.mem_univ _)
        (by rw [hr]; exact hv)
      rw [hA] at ha
      exact ⟨a, ha, hah⟩
  rw [h1, Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

theorem decomposition (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (f : Fin m → ℕ) (hfE : ∑ e, f e = n - 1)
    (hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + f e := by
  obtain ⟨A, hA, hmult⟩ := edmonds_weighted_packing G r
    (fun e => (if e ∈ T then 1 else 0) + f e) 2 hcut
  refine ⟨A 0, A 1, hA 0, hA 1, ?_⟩
  have hle : ∀ e, (if e ∈ A 0 then 1 else 0) + (if e ∈ A 1 then 1 else 0) ≤
      (if e ∈ T then 1 else 0) + f e := by
    intro e
    have h := hmult e
    have : (Finset.univ.filter (fun s : Fin 2 => e ∈ A s)).card =
        (if e ∈ A 0 then 1 else 0) + (if e ∈ A 1 then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]
    rw [this] at h; exact h
  have hsumL : ∑ e, ((if e ∈ A 0 then 1 else 0) + (if e ∈ A 1 then 1 else 0)) = 2 * (n - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [tree_card G r _ (hA 0), tree_card G r _ (hA 1)]; simp only [Nat.cast_id]; ring
  have hsumR : ∑ e, ((if e ∈ T then 1 else 0) + f e) = 2 * (n - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_boole, hfE]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [tree_card G r _ hT]; simp only [Nat.cast_id]; ring
  intro e
  by_contra hne
  have hlt := lt_of_le_of_ne (hle e) hne
  have : ∑ e, ((if e ∈ A 0 then 1 else 0) + (if e ∈ A 1 then 1 else 0)) <
      ∑ e, ((if e ∈ T then 1 else 0) + f e) :=
    Finset.sum_lt_sum (fun e _ => hle e) ⟨e, Finset.mem_univ _, hlt⟩
  omega

end TWO

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (f : Fin m → ℕ) (hfE : ∑ e, f e = n - 1)
    (hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    ∃ T₁ T₂, IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        (if e ∈ T then 1 else 0) + f e :=
  TWO.decomposition G r T hT f hfE hcut
