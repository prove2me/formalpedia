-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.level_mass_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:37.369261+00:00
-- url     : https://prove2.me/submissions/fff00a60-40f5-4078-a3ea-f0f0f74e6161

import Theorems.hex_4c.hex_67.Thm_ChenCapacityTerminals_Exact_Trace_region_mass_bound

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- one recursion level: pairwise disjoint groups of remaining labels
    (∀ F : Finset (Finset ℕ), (∀ J ∈ F, J ⊆ C) → (F : Set (Finset ℕ)).PairwiseDisjoint id →
      (∑ J ∈ F, ((mass (fun n => if n % 2 = 0 then 3 else 2)
          ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ)) ≤
        5 * (F.biUnion id).card) ∧
    -- a recursion tree: D levels, each a pairwise disjoint family of subgroups of one list J₀
    (∀ (J₀ : Finset ℕ) (D : ℕ) (lev : ℕ → Finset (Finset ℕ)), J₀ ⊆ C →
      (∀ i < D, ∀ J ∈ lev i, J ⊆ J₀) → (∀ i < D, (lev i : Set (Finset ℕ)).PairwiseDisjoint id) →
      (∑ i ∈ range D, ∑ J ∈ lev i, ((mass (fun n => if n % 2 = 0 then 3 else 2)
          ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ)) ≤
        5 * D * J₀.card) := by
  intro e G C R
  have level : ∀ F : Finset (Finset ℕ), (∀ J ∈ F, J ⊆ C) → (F : Set (Finset ℕ)).PairwiseDisjoint id →
      (∑ J ∈ F, ((mass (fun n => if n % 2 = 0 then 3 else 2)
          ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ)) ≤
        5 * (F.biUnion id).card := by
    intro F hF hdisj
    have hone : ∀ J ∈ F, ((mass (fun n => if n % 2 = 0 then 3 else 2)
        ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤ 5 * (J.card : ℝ) := by
      intro J hJ
      have h : ((mass (fun n => if n % 2 = 0 then 3 else 2)
          ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          5 * (J ∩ (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z).card :=
        (Trace.region_mass_bound O hO P z hz J (hF J hJ)).1
      have c : ((J ∩ (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z).card : ℝ) ≤ J.card := by
        exact_mod_cast card_le_card inter_subset_left
      linarith
    calc _ ≤ ∑ J ∈ F, 5 * (J.card : ℝ) := sum_le_sum hone
      _ = 5 * (F.biUnion id).card := by
        rw [← mul_sum, card_biUnion hdisj]
        push_cast
        simp
  refine ⟨level, ?_⟩
  intro J₀ D lev hJ₀ hsub hdisj
  calc _ ≤ ∑ i ∈ range D, 5 * ((((lev i).biUnion id).card : ℕ) : ℝ) := by
        apply sum_le_sum
        intro i hi
        exact level (lev i) (fun J hJ => (hsub i (mem_range.mp hi) J hJ).trans hJ₀)
          (hdisj i (mem_range.mp hi))
    _ ≤ ∑ _i ∈ range D, 5 * (J₀.card : ℝ) := by
        apply sum_le_sum
        intro i hi
        have : ((lev i).biUnion id).card ≤ J₀.card :=
          card_le_card (biUnion_subset.mpr fun J hJ => hsub i (mem_range.mp hi) J hJ)
        have : (((lev i).biUnion id).card : ℝ) ≤ J₀.card := by exact_mod_cast this
        linarith
    _ = 5 * D * J₀.card := by rw [sum_const, card_range, nsmul_eq_mul]; ring
