-- Prove2me | solution 1 for Sublemma.MSE.mse_69325
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:19.060283+00:00
-- url     : https://prove2.me/submissions/2dbc3228-c606-4a7f-959d-a1e29e8f506d

import Mathlib
import Definitions.hex_9d.hex_c3.Def_Sublemma_Rem_mse_69325

set_option autoImplicit false

open Problem

open Problem

private def lines : Option (ZMod 5) → Golfer → ZMod 5
  | none, p => p.1
  | some d, p => p.2-d*p.1

private theorem exampleSchedule : valid lines := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · unfold lines
    decide +kernel
  · intro d e hde p q hd he
    cases d with
    | none =>
      cases e with
      | none => exact (hde rfl).elim
      | some e =>
        have h₁ : p.1 = q.1 := hd
        have h₂ : p.2 = q.2 := by
          change p.2-e*p.1 = q.2-e*q.1 at he
          rw [h₁] at he
          linear_combination he
        exact Prod.ext h₁ h₂
    | some d =>
      cases e with
      | none =>
        have h₁ : p.1 = q.1 := he
        have h₂ : p.2 = q.2 := by
          change p.2-d*p.1 = q.2-d*q.1 at hd
          rw [h₁] at hd
          linear_combination hd
        exact Prod.ext h₁ h₂
      | some e =>
        have hne : e-d ≠ 0 := sub_ne_zero.mpr (fun h => hde (congrArg some h.symm))
        change p.2-d*p.1 = q.2-d*q.1 at hd
        change p.2-e*p.1 = q.2-e*q.1 at he
        have hm : (e-d)*(p.1-q.1)=0 := by linear_combination hd-he
        have h₁ : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hne)
        rw [h₁] at hd
        exact Prod.ext h₁ (by linear_combination hd)

theorem solution :
    (∃ g : Option (ZMod 5) → Golfer → ZMod 5, valid g) ∧
    (∀ {D : Type} [Fintype D] (g : D → Golfer → ZMod 5), valid g → Fintype.card D ≤ 6) := by
  refine ⟨⟨lines,exampleSchedule⟩, ?_⟩
  intro D _ g hg
  classical
  let p : Golfer := (0,0)
  let f (d : D) := (Finset.univ.filter (fun q => g d q = g d p)).erase p
  have hf (d : D) : (f d).card = 4 := by
    have h := Finset.card_erase_add_one
      (show p ∈ Finset.univ.filter (fun q => g d q = g d p) by simp)
    change (f d).card+1 = _ at h
    rw [hg.1 d (g d p)] at h
    omega
  have hdis : ((Finset.univ : Finset D) : Set D).PairwiseDisjoint f := by
    intro d _ e _ hne
    apply Finset.disjoint_left.mpr
    intro q hd he
    have hd' := Finset.mem_erase.mp hd
    have he' := Finset.mem_erase.mp he
    exact hd'.1 (hg.2 d e hne q p (Finset.mem_filter.mp hd'.2).2 (Finset.mem_filter.mp he'.2).2)
  have hsub : Finset.univ.biUnion f ⊆ (Finset.univ : Finset Golfer).erase p := by
    intro q hq
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,Finset.mem_univ _⟩
  have hbound := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis] at hbound
  have hmul : Fintype.card D * 4 ≤ 24 := by
    simpa [hf, Finset.sum_const, Finset.card_erase_of_mem, Fintype.card_prod, ZMod.card] using hbound
  omega
