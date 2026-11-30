-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Trace.sibling_regions_add
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:24:50.531133+00:00
-- url     : https://prove2.me/submissions/0e730391-4b9e-41cf-a6ac-3b3efb500de0

import Theorems.hex_01.hex_c5.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_group_regions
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
    -- two sibling groups with disjoint active labels
    ∀ J₁ ⊆ C, ∀ J₂ ⊆ C, Disjoint J₁ J₂ →
      -- their regions' masses add to at most 5 per active label of the parent group ...
      ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) +
          ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
        5 * (J₁ ∪ J₂).card ∧
      -- ... although the regions share a whole pair whenever the siblings split it
      ∀ i : ℕ, 2 + 2 * i ∈ J₁ → 3 + 2 * i ∈ J₂ →
        ({2 + 2 * i, 3 + 2 * i} : Finset ℕ) ⊆
          (O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z ∩ (O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z := by
  intro e G C R J₁ hJ₁ J₂ hJ₂ hd
  have m1 : ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
      5 * (J₁ ∩ (O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z).card :=
    (Trace.region_mass_bound O hO P z hz J₁ hJ₁).1
  have m2 : ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
      5 * (J₂ ∩ (O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z).card :=
    (Trace.region_mass_bound O hO P z hz J₂ hJ₂).1
  have r1 : (O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∃ m ∈ J₁, n / 2 = m / 2 :=
    Trace.final_batch_group_regions O hO P z hz J₁ hJ₁
  have r2 : (O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∃ m ∈ J₂, n / 2 = m / 2 :=
    Trace.final_batch_group_regions O hO P z hz J₂ hJ₂
  constructor
  · have c1 := card_le_card (inter_subset_left : J₁ ∩ (O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z ⊆ J₁)
    have c2 := card_le_card (inter_subset_left : J₂ ∩ (O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z ⊆ J₂)
    have hu : (J₁ ∪ J₂).card = J₁.card + J₂.card := card_union_of_disjoint hd
    have c1' : ((J₁ ∩ (O ⟨enclosureNetwork R J₁ 32 z, 0, z⟩).shore.erase z).card : ℝ) ≤ J₁.card := by
      exact_mod_cast c1
    have c2' : ((J₂ ∩ (O ⟨enclosureNetwork R J₂ 32 z, 0, z⟩).shore.erase z).card : ℝ) ≤ J₂.card := by
      exact_mod_cast c2
    have hu' : ((J₁ ∪ J₂).card : ℝ) = J₁.card + J₂.card := by exact_mod_cast hu
    rw [hu']
    linarith
  · intro i ha hb
    rw [r1, r2]
    intro n hn
    rw [mem_insert, mem_singleton] at hn
    have haC := hJ₁ ha
    have hbC := hJ₂ hb
    rw [mem_inter, mem_filter, mem_filter]
    rcases hn with rfl | rfl
    · exact ⟨⟨haC, _, ha, rfl⟩, haC, _, hb, by omega⟩
    · exact ⟨⟨hbC, _, ha, by omega⟩, hbC, _, hb, rfl⟩
