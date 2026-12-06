-- Prove2me | solution 1 for SubquadCutReach.Faster.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:59:54.389563+00:00
-- url     : https://prove2.me/submissions/0ed796f3-cabc-4408-8053-c9aa353c66e1

import Definitions.hex_cb.hex_0b.Def_SubquadCutReach_Faster_Graphs

set_option autoImplicit false
open scoped BigOperators

namespace SubquadCutReach.Faster

namespace L32

variable {n : ℕ}

open Classical in
theorem outCut_eq (G : Digraph n) (S : Finset (Fin n)) :
    (outCut G S : ℤ) = ∑ a : Fin n, ∑ b : Fin n,
      if G a b ∧ a ∈ S ∧ b ∉ S then 1 else 0 := by
  unfold outCut
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

open Classical in
theorem cut_eq (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (cut H S : ℤ) = ∑ a : Fin n, ∑ b : Fin n,
      if H.Adj a b ∧ a ∈ S ∧ b ∉ S then 1 else 0 := by
  unfold cut
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  rfl

open Classical in
theorem imb_eq (G : Digraph n) (v : Fin n) :
    imbalance G v = (∑ b : Fin n, if G v b then (1 : ℤ) else 0) -
      ∑ a : Fin n, if G a v then (1 : ℤ) else 0 := by
  unfold imbalance
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rfl

open Classical in
/-- The key identity: `2·out(S) = cut(S) + ∑_{v ∈ S} imb(v)`. -/
theorem two_out (G : Digraph n) (hG : Oriented G) (H : SimpleGraph (Fin n))
    (hH : ∀ a b, H.Adj a b ↔ G a b ∨ G b a) (S : Finset (Fin n)) :
    2 * (outCut G S : ℤ) = cut H S + ∑ v ∈ S, imbalance G v := by
  rw [outCut_eq, cut_eq]
  simp only [imb_eq]
  have hS : ∀ g : Fin n → ℤ, ∑ v ∈ S, g v = ∑ v, if v ∈ S then g v else 0 := by
    intro g; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have himb : ∑ v ∈ S, ((∑ b : Fin n, if G v b then (1 : ℤ) else 0) -
      ∑ a : Fin n, if G a v then (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, ((if G a b ∧ a ∈ S then 1 else 0) -
        (if G a b ∧ b ∈ S then 1 else 0)) := by
    rw [Finset.sum_sub_distrib, hS, hS]
    have e1 : ∀ a : Fin n, (if a ∈ S then ∑ b : Fin n, (if G a b then (1 : ℤ) else 0) else 0) =
        ∑ b : Fin n, if G a b ∧ a ∈ S then (1 : ℤ) else 0 := by
      intro a; by_cases h : a ∈ S <;> simp [h]
    have e2 : ∀ b : Fin n, (if b ∈ S then ∑ a : Fin n, (if G a b then (1 : ℤ) else 0) else 0) =
        ∑ a : Fin n, if G a b ∧ b ∈ S then (1 : ℤ) else 0 := by
      intro b; by_cases h : b ∈ S <;> simp [h]
    simp only [e1, e2]
    rw [Finset.sum_comm (f := fun b a => if G a b ∧ b ∈ S then (1:ℤ) else 0),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_sub_distrib]
  have hswap : ∑ a : Fin n, ∑ b : Fin n, (if G b a ∧ a ∈ S ∧ b ∉ S then (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if G a b ∧ b ∈ S ∧ a ∉ S then (1 : ℤ) else 0) :=
    Finset.sum_comm
  have hcut : ∑ a : Fin n, ∑ b : Fin n, (if H.Adj a b ∧ a ∈ S ∧ b ∉ S then (1 : ℤ) else 0) =
      ∑ a : Fin n, ∑ b : Fin n, ((if G a b ∧ a ∈ S ∧ b ∉ S then (1 : ℤ) else 0) +
        (if G a b ∧ b ∈ S ∧ a ∉ S then 1 else 0)) := by
    have hsplit : ∑ a : Fin n, ∑ b : Fin n, ((if G a b ∧ a ∈ S ∧ b ∉ S then (1 : ℤ) else 0) +
        (if G a b ∧ b ∈ S ∧ a ∉ S then 1 else 0)) =
        (∑ a : Fin n, ∑ b : Fin n, if G a b ∧ a ∈ S ∧ b ∉ S then (1 : ℤ) else 0) +
        ∑ a : Fin n, ∑ b : Fin n, if G a b ∧ b ∈ S ∧ a ∉ S then (1 : ℤ) else 0 := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, ← hswap]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [hH]
    by_cases h1 : G a b
    · have h2 : ¬ G b a := hG.2 a b h1
      simp [h1, h2]
    · by_cases h2 : G b a <;> simp [h1, h2]
  rw [himb, hcut, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases h : G a b <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [h, ha, hb]

theorem induced_oriented (G : Digraph n) (hG : Oriented G) (D : Rule n) :
    Oriented (induced (skeleton G hG) D) := by
  refine ⟨fun v h => (skeleton G hG).loopless.irrefl v h.1, fun u v h1 h2 => ?_⟩
  rcases h1 with ⟨-, h1⟩
  rcases h2 with ⟨-, h2⟩
  unfold directs at h1 h2
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact absurd (a1.trans a2) (lt_irrefl _)
  · rw [b1] at b2; exact absurd b2 (by simp)
  · rw [b1] at b2; exact absurd b2 (by simp)
  · exact absurd (a1.trans a2) (lt_irrefl _)

theorem induced_skel (G : Digraph n) (hG : Oriented G) (D : Rule n) (a b : Fin n) :
    (skeleton G hG).Adj a b ↔
      induced (skeleton G hG) D a b ∨ induced (skeleton G hG) D b a := by
  constructor
  · intro h
    have hne : a ≠ b := (skeleton G hG).ne_of_adj h
    unfold induced directs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · cases hD : D a b
      · right; exact ⟨h.symm, Or.inr ⟨hlt, rfl⟩⟩
      · left; exact ⟨h, Or.inl ⟨hlt, rfl⟩⟩
    · cases hD : D b a
      · left; exact ⟨h, Or.inr ⟨hgt, rfl⟩⟩
      · right; exact ⟨h.symm, Or.inl ⟨hgt, rfl⟩⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm

open Classical in
theorem exit_edge (G : Digraph n) (S : Finset (Fin n)) (s t : Fin n)
    (hst : Relation.ReflTransGen G s t) (hs : s ∈ S) (ht : t ∉ S) :
    ∃ a b, G a b ∧ a ∈ S ∧ b ∉ S := by
  induction hst with
  | refl => exact absurd hs ht
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, c, hbc, hb, ht⟩
    · exact ih hb

theorem reach_transfer (G₁ G₂ : Digraph n) (h : ∀ S, outCut G₁ S = outCut G₂ S)
    (s t : Fin n) (hst : reachable G₁ s t) : reachable G₂ s t := by
  classical
  by_contra hno
  set S := Finset.univ.filter (fun v => reachable G₂ s v)
  have hs : s ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have ht : t ∉ S := by simpa [S] using hno
  obtain ⟨a, b, hab, ha, hb⟩ := exit_edge G₁ S s t hst hs ht
  have hpos : 0 < outCut G₁ S := by
    unfold outCut
    exact Finset.card_pos.2 ⟨(a, b), by simp [hab, ha, hb]⟩
  have hzero : outCut G₂ S = 0 := by
    unfold outCut
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ - ⟨hxy, hx, hy⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hy (Relation.ReflTransGen.tail hx hxy)
  rw [h S] at hpos
  omega

end L32

open L32 in
theorem lemma_3_2' {n : ℕ} (G : Digraph n) (hG : Oriented G) (D : Rule n)
    (hb : imbalance (induced (skeleton G hG) D) = imbalance G) :
    (∀ S, outCut (induced (skeleton G hG) D) S = outCut G S) ∧
    ∀ s t, reachable (induced (skeleton G hG) D) s t ↔ reachable G s t := by
  have hcut : ∀ S, outCut (induced (skeleton G hG) D) S = outCut G S := by
    intro S
    have h1 := two_out (induced (skeleton G hG) D) (induced_oriented G hG D) (skeleton G hG)
      (induced_skel G hG D) S
    have h2 := two_out G hG (skeleton G hG) (fun a b => Iff.rfl) S
    rw [hb] at h1
    omega
  refine ⟨hcut, fun s t => ⟨reach_transfer _ _ hcut s t,
    reach_transfer _ _ (fun S => (hcut S).symm) s t⟩⟩

end SubquadCutReach.Faster

open SubquadCutReach.Faster in
theorem solution {n : ℕ} (G : Digraph n) (hG : Oriented G) (D : Rule n)
    (hb : imbalance (induced (skeleton G hG) D) = imbalance G) :
    (∀ S, outCut (induced (skeleton G hG) D) S = outCut G S) ∧
    ∀ s t, reachable (induced (skeleton G hG) D) s t ↔ reachable G s t :=
  lemma_3_2' G hG D hb

#print axioms solution
