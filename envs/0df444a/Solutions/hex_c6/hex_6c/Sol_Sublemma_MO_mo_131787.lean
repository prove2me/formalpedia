-- Prove2me | solution 1 for Sublemma.MO.mo_131787
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:40.020997+00:00
-- url     : https://prove2.me/submissions/bb391770-9950-451f-9b08-81991c34e0f0

import Mathlib
import Definitions.hex_da.hex_62.Def_Sublemma_Rem_mo_131787

set_option autoImplicit false

open Problem

open Problem
private theorem mem_step {α : Type} [DecidableEq α] [SemilatticeInf α] {S : Finset α} {x : α} : x ∈ lcaStep S ↔ ∃ a ∈ S, ∃ b ∈ S, a ⊓ b = x := by
 constructor
 · intro hx; rcases Finset.mem_union.mp hx with hx|hx
   · exact ⟨x,hx,x,hx,inf_idem x⟩
   · obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hx
     exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,he⟩
 · rintro ⟨a,ha,b,hb,rfl⟩
   exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))
private theorem meet_three {α : Type} [SemilatticeInf α] (h : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (a b c : α) : (a ⊓ b) ⊓ c = a ⊓ b ∨ (a ⊓ b) ⊓ c = b ⊓ c := by
 rcases (h b).total (show a ⊓ b ∈ Set.Iic b from inf_le_right) (show b ⊓ c ∈ Set.Iic b from inf_le_left) with hl|hr
 · exact Or.inl (le_antisymm inf_le_left (le_inf le_rfl (hl.trans inf_le_right)))
 · exact Or.inr (le_antisymm (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (le_inf hr inf_le_right))
private theorem step_closed {α : Type} [DecidableEq α] [SemilatticeInf α] (h : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) : lcaStep (lcaStep S) ⊆ lcaStep S := by
 intro x hx; obtain ⟨u,hu,v,hv,rfl⟩ := mem_step.mp hx; obtain ⟨a,ha,b,hb,rfl⟩ := mem_step.mp hu; obtain ⟨c,hc,d,hd,rfl⟩ := mem_step.mp hv
 have trip : ∀ {p q r : α}, p ∈ S → q ∈ S → r ∈ S → (p ⊓ q) ⊓ r ∈ lcaStep S := by
  intro p q r hp hq hr; rcases meet_three h p q r with e|e
  · exact mem_step.mpr ⟨p,hp,q,hq,e.symm⟩
  · exact mem_step.mpr ⟨q,hq,r,hr,e.symm⟩
 rw [← inf_assoc]; rcases meet_three h a b c with e|e
 · rw [e]; exact trip ha hb hd
 · rw [e]; exact trip hb hc hd
private theorem lower_old {α : Type} [SemilatticeInf α] (h : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) {a s t : α} (hlt : a ⊓ s < a ⊓ t) : s ⊓ t = a ⊓ s := by
 rcases (h t).total (show s ⊓ t ∈ Set.Iic t from inf_le_right) (show a ⊓ t ∈ Set.Iic t from inf_le_right) with hl|hr
 · exact le_antisymm (le_inf (hl.trans inf_le_left) inf_le_left) (le_inf inf_le_right (hlt.le.trans inf_le_right))
 · exact (hlt.not_ge (le_inf inf_le_left (hr.trans inf_le_left))).elim
private theorem step_bound {α : Type} [DecidableEq α] [SemilatticeInf α] (h : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) : S.Nonempty → (lcaStep S).card ≤ 2 * S.card - 1 := by
 induction S using Finset.induction_on with
 | empty => simp
 | @insert a S ha ih =>
  intro hn; by_cases hs : S.Nonempty
  · let U := S.image (fun s => a ⊓ s) \ lcaStep S
    have hU : U.card ≤ 1 := by
     apply Finset.card_le_one.mpr; intro x hx y hy
     change x ∈ S.image (fun s => a ⊓ s) \ lcaStep S at hx
     change y ∈ S.image (fun s => a ⊓ s) \ lcaStep S at hy
     obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx; obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
     obtain ⟨s,hsm,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨t,htm,rfl⟩ := Finset.mem_image.mp hy
     rcases (h a).total (show a ⊓ s ∈ Set.Iic a from inf_le_left) (show a ⊓ t ∈ Set.Iic a from inf_le_left) with hst|hts
     · by_contra hne; exact hx' (mem_step.mpr ⟨s,hsm,t,htm,lower_old h (lt_of_le_of_ne hst hne)⟩)
     · by_contra hne; exact hy' (mem_step.mpr ⟨t,htm,s,hsm,lower_old h (lt_of_le_of_ne hts (Ne.symm hne))⟩)
    have hnew {s : α} (hsm : s ∈ S) : a ⊓ s ∈ insert a (lcaStep S ∪ U) := by
     by_cases hp : a ⊓ s ∈ lcaStep S
     · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
     · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hsm,hp⟩))
    have hsub : lcaStep (insert a S) ⊆ insert a (lcaStep S ∪ U) := by
     intro x hx; obtain ⟨p,hp,q,hq,rfl⟩ := mem_step.mp hx
     rcases Finset.mem_insert.mp hp with hp|hp
     · subst p; rcases Finset.mem_insert.mp hq with hq|hq
       · subst q; simp
       · exact hnew hq
     · rcases Finset.mem_insert.mp hq with hq|hq
       · subst q; rw [inf_comm]; exact hnew hp
       · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_step.mpr ⟨p,hp,q,hq,rfl⟩))
    have hc := Finset.card_le_card hsub
    have hd := Finset.card_insert_le a (lcaStep S ∪ U)
    have he := Finset.card_union_le (lcaStep S) U
    have hf := ih hs
    have hspos := hs.card_pos
    rw [Finset.card_insert_of_notMem ha]
    have hcalc : 1 + ((lcaStep S).card + U.card) ≤ 2 * S.card + 1 := by omega
    omega
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs; subst S; simp [lcaStep]
theorem solution : ∀ (α : Type) [Fintype α] [DecidableEq α] [SemilatticeInf α],
    (∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) →
    ∀ S : Finset α, S.Nonempty → ∀ m : ℕ, (lcaStep^[m] S).card ≤ 2 * S.card - 1 := by
 intro α _ _ _ h S hS m
 have hsub : ∀ n : ℕ, lcaStep^[n] S ⊆ lcaStep S := by
  intro n; induction n with
  | zero => exact Finset.subset_union_left
  | succ n ih =>
   rw [Function.iterate_succ_apply']; apply Finset.Subset.trans _ (step_closed h S)
   intro x hx; obtain ⟨a,ha,b,hb,e⟩ := mem_step.mp hx
   exact mem_step.mpr ⟨a,ih ha,b,ih hb,e⟩
 exact (Finset.card_le_card (hsub m)).trans (step_bound h S hS)
