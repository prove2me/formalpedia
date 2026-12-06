-- Prove2me | solution 1 for MinCostArbPacking.Main.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:01:36.146249+00:00
-- url     : https://prove2.me/submissions/d72a4138-8383-4c36-b75e-301d47d17907

import Mathlib
import Definitions.hex_2f.hex_09.Def_MinCostArbPacking_Main_Graph

set_option autoImplicit false

noncomputable section
open Classical

namespace MinCostArbPacking.Main

namespace L33

variable {V E : Type} [Fintype V] [Fintype E]

theorem sum_inDeg (G : Digraph V E) (I : Finset E) (T : Finset V) :
    ∑ v ∈ T, G.inDeg I v = (G.induced I T).card + G.inDegSet I T := by
  have h1 : (I.filter (fun e => G.head e ∈ T)).card =
      ∑ v ∈ T, ((I.filter (fun e => G.head e ∈ T)).filter (fun e => G.head e = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => (Finset.mem_filter.1 he).2)
  have h2 : ∀ v ∈ T, ((I.filter (fun e => G.head e ∈ T)).filter (fun e => G.head e = v)) =
      I.filter (fun e => G.head e = v) := by
    intro v hv
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h' ▸ hv⟩, h'⟩
  have h3 := Finset.card_filter_add_card_filter_not
    (s := I.filter (fun e => G.head e ∈ T)) (fun e => G.tail e ∈ T)
  have h4 : (I.filter (fun e => G.head e ∈ T)).filter (fun e => G.tail e ∈ T) = G.induced I T := by
    ext e; simp only [Digraph.induced, Finset.mem_filter]; tauto
  have h5 : (I.filter (fun e => G.head e ∈ T)).filter (fun e => ¬ G.tail e ∈ T) =
      I.filter (fun e => G.head e ∈ T ∧ G.tail e ∉ T) := by
    ext e; simp only [Finset.mem_filter]; tauto
  unfold Digraph.inDeg Digraph.inDegSet
  rw [Finset.sum_congr rfl (fun v hv => (congrArg Finset.card (h2 v hv)).symm), ← h1, ← h3, h4, h5]

theorem lemma_3_3' (G : Digraph V E) (k : ℕ) (r : V) (I : Finset E)
    (hr : G.inDeg I r = 0) (hdeg : ∀ v, v ≠ r → G.inDeg I v ≤ k)
    (T : Finset V) (hT : G.IsTight k I T) :
    (r ∉ T → G.defiSet k r I T = (k : ℤ) - (G.inDegSet I T : ℤ) ∧ G.defiSet k r I T ≤ k) ∧
      (r ∈ T → G.defiSet k r I T = 0) := by
  obtain ⟨hne, htight⟩ := hT
  have hsum := sum_inDeg G I T
  have hcard : 1 ≤ T.card := Finset.card_pos.2 hne
  have hsumZ : ∑ v ∈ T, (G.inDeg I v : ℤ) =
      (k : ℤ) * ((T.card : ℤ) - 1) + (G.inDegSet I T : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hsum
    simp only [Nat.cast_sum, Nat.cast_add] at this
    rw [this, htight]
    push_cast [Nat.cast_sub hcard]
    ring
  -- defi with the root removed
  have hdef : G.defiSet k r I T = ∑ v ∈ T, ((k : ℤ) - (G.inDeg I v : ℤ)) -
      (if r ∈ T then (k : ℤ) else 0) := by
    unfold Digraph.defiSet Digraph.defi
    split_ifs with hrT
    · rw [← Finset.add_sum_erase T _ hrT, ← Finset.add_sum_erase T _ hrT, if_pos rfl, hr]
      have : ∀ v ∈ T.erase r, (if v = r then (0 : ℤ) else (k : ℤ) - (G.inDeg I v : ℤ)) =
          (k : ℤ) - (G.inDeg I v : ℤ) := fun v hv => if_neg (Finset.ne_of_mem_erase hv)
      rw [Finset.sum_congr rfl this]
      push_cast; ring
    · rw [sub_zero]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [if_neg (fun h : v = r => hrT (h ▸ hv))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumZ] at hdef
  refine ⟨fun hrT => ?_, fun hrT => ?_⟩
  · rw [if_neg hrT] at hdef
    have hdef' : G.defiSet k r I T = (k : ℤ) - (G.inDegSet I T : ℤ) := by rw [hdef]; ring
    refine ⟨hdef', ?_⟩
    rw [hdef']; have := (G.inDegSet I T).cast_nonneg (α := ℤ); linarith
  · rw [if_pos hrT] at hdef
    have hdef' : G.defiSet k r I T = -(G.inDegSet I T : ℤ) := by rw [hdef]; ring
    have hnonneg : 0 ≤ G.defiSet k r I T := by
      unfold Digraph.defiSet
      refine Finset.sum_nonneg (fun v _ => ?_)
      unfold Digraph.defi
      split_ifs with h
      · exact le_refl _
      · have := hdeg v h; omega
    have := (G.inDegSet I T).cast_nonneg (α := ℤ)
    linarith

end L33

end MinCostArbPacking.Main

open MinCostArbPacking.Main in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Digraph V E) (k : ℕ) (hk : 1 ≤ k) (r : V) (I : Finset E)
    (hI : G.IndepK k I) (hr : G.inDeg I r = 0) (hdeg : ∀ v, v ≠ r → G.inDeg I v ≤ k)
    (T : Finset V) (hT : G.IsTight k I T) :
    (r ∉ T → G.defiSet k r I T = (k : ℤ) - (G.inDegSet I T : ℤ) ∧ G.defiSet k r I T ≤ k) ∧
      (r ∈ T → G.defiSet k r I T = 0) :=
  L33.lemma_3_3' G k r I hr hdeg T hT

#print axioms solution
