-- Prove2me | solution 1 for PvsNP.monotone_patch_history_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:46:29.175476+00:00
-- url     : https://prove2.me/submissions/08da0206-2a20-4155-ad9e-2515692913ac

import Mathlib

set_option autoImplicit false

theorem solution {Block Value : Type*}
    [Fintype Block] [DecidableEq Value] (base final : Block → Value) (rounds : ℕ) :
    Nat.card {h : Fin (rounds + 1) → Block → Value //
      h 0 = base ∧ h (Fin.last rounds) = final ∧
        ∀ b i j, i ≤ j → h i b ≠ base b → h j b = h i b} ≤
      (rounds + 1) ^ (Finset.univ.filter (fun b => final b ≠ base b)).card := by
  classical
  let Changed := {b // b ∈ Finset.univ.filter (fun b : Block => final b ≠ base b)}
  let History := {h : Fin (rounds + 1) → Block → Value //
    h 0 = base ∧ h (Fin.last rounds) = final ∧
      ∀ b i j, i ≤ j → h i b ≠ base b → h j b = h i b}
  let nonbase (h : History) (b : Block) :=
    (Finset.univ : Finset (Fin (rounds + 1))).filter (fun i => h.val i b ≠ base b)
  have lastValue (h : History) (b : Block) (i : Fin (rounds + 1))
      (hne : h.val i b ≠ base b) : h.val i b = final b := by
    exact (h.prop.2.2 b i (Fin.last rounds) (Fin.le_last i) hne).symm.trans
      (congrFun h.prop.2.1 b)
  have nonempty (h : History) (b : Changed) : (nonbase h b.val).Nonempty := by
    refine ⟨Fin.last rounds, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [congrFun h.prop.2.1 b.val]
    exact (Finset.mem_filter.mp b.prop).2
  let encode (h : History) (b : Changed) : Fin (rounds + 1) :=
    (nonbase h b.val).min' (nonempty h b)
  have readout (h : History) (b : Changed) (i : Fin (rounds + 1)) :
      h.val i b.val = if i < encode h b then base b.val else final b.val := by
    split_ifs with hlt
    · by_contra hne
      have member : i ∈ nonbase h b.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact (not_lt_of_ge (Finset.min'_le _ _ member)) hlt
    · have member : encode h b ∈ nonbase h b.val := Finset.min'_mem _ _
      have changed := (Finset.mem_filter.mp member).2
      exact (h.prop.2.2 b.val (encode h b) i (le_of_not_gt hlt) changed).trans
        (lastValue h b.val _ changed)
  have inject : Function.Injective encode := by
    intro a b equal
    apply Subtype.ext
    funext i block
    by_cases changed : final block = base block
    · have unchanged (h : History) : h.val i block = base block := by
        by_contra hne
        exact hne ((lastValue h block i hne).trans changed)
      exact (unchanged a).trans (unchanged b).symm
    · let slot : Changed := ⟨block, Finset.mem_filter.mpr ⟨Finset.mem_univ _, changed⟩⟩
      change a.val i slot.val = b.val i slot.val
      rw [readout, readout, congrFun equal slot]
  calc
    _ ≤ Nat.card (Changed → Fin (rounds + 1)) := Nat.card_le_card_of_injective encode inject
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      rw [show Fintype.card Changed = (Finset.univ.filter (fun b => final b ≠ base b)).card
        from Fintype.card_coe _]

#print axioms solution
