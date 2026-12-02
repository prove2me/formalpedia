-- Prove2me | solution 1 for SkipListConc.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:56:02.722818+00:00
-- url     : https://prove2.me/submissions/8f8ace65-f042-430e-ba4c-a044cf2a90ad

import Mathlib
import Definitions.hex_d4.hex_ce.Def_SkipListConc_Wlev
import Definitions.hex_5f.hex_9a.Def_SkipListConc_vertCost

section
namespace SkipListConc.Dev.L413

lemma height_pos (p : ℝ) {K : ℕ} {α Ω : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (ω : Ω) :
    ∀ j, 1 ≤ SkipListConc.height p ξ x j ω
  | 0 => by simp [SkipListConc.height]
  | 1 => by simp [SkipListConc.height]; omega
  | j + 2 => by
      have := height_pos p ξ x ω (j + 1)
      unfold SkipListConc.height
      split_ifs <;> omega

lemma sum_regroup {α β : Type*} [DecidableEq α] [AddCommMonoid β] (G : α → ℕ → β) :
    ∀ (σ : List α) (S : Finset α), σ.toFinset ⊆ S →
      ∑ t ∈ Finset.range σ.length, (σ[t]?).elim 0 (fun x => G x ((σ.take t).count x)) =
        ∑ x ∈ S, ∑ j ∈ Finset.range (σ.count x), G x j := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil => intro S _; simp
  | append_singleton l a ih =>
    intro S hS
    have hl : l.toFinset ⊆ S := fun x hx => hS (by simp [hx])
    have haS : a ∈ S := hS (by simp)
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    have h1 : ∑ t ∈ Finset.range l.length,
        ((l ++ [a])[t]?).elim 0 (fun x => G x (((l ++ [a]).take t).count x)) =
        ∑ t ∈ Finset.range l.length, (l[t]?).elim 0 (fun x => G x ((l.take t).count x)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [List.getElem?_append_left ht, List.take_append_of_le_length ht.le]
    rw [h1, ih S hl]
    have h2 : ((l ++ [a])[l.length]?).elim 0
        (fun x => G x (((l ++ [a]).take l.length).count x)) = G a (l.count a) := by
      simp
    rw [h2]
    have h3 : ∀ x, ∑ j ∈ Finset.range ((l ++ [a]).count x), G x j =
        ∑ j ∈ Finset.range (l.count x), G x j + if x = a then G a (l.count a) else 0 := by
      intro x
      rw [List.count_append]
      by_cases hx : x = a
      · subst hx; simp [Finset.sum_range_succ]
      · have : [a].count x = 0 := by simp [List.count_singleton, Ne.symm hx]
        simp [this, hx]
    rw [Finset.sum_congr rfl (fun x _ => h3 x), Finset.sum_add_distrib]
    simp [haS]

end SkipListConc.Dev.L413

namespace SkipListConc

theorem chk_lemma_4_13 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*} [DecidableEq α]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (L : ℕ) (hL : 1 ≤ L) :
    ∀ ω : Ω, Wlev p ξ σ L ω = vertCost p ξ σ L ω := by
  intro ω
  have hW : Wlev p ξ σ L ω = ∑ t : Fin σ.length, (L + 1 - servedHeight p ξ σ t ω) := by
    unfold Wlev levelW
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    have hs := Dev.L413.height_pos p ξ (σ.get t) ω ((σ.take t).count (σ.get t))
    have hs' : 1 ≤ servedHeight p ξ σ t ω := hs
    rw [← Finset.card_filter]
    have : (Finset.Icc 1 L).filter (fun ℓ => servedHeight p ξ σ t ω ≤ ℓ) =
        Finset.Icc (servedHeight p ξ σ t ω) L := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]
  rw [hW]
  unfold vertCost dVert
  have := Dev.L413.sum_regroup (fun x j => L + 1 - height p ξ x j ω) σ σ.toFinset subset_rfl
  rw [← this, ← Fin.sum_univ_eq_sum_range
    (fun t => (σ[t]?).elim 0 (fun x => (fun x j => L + 1 - height p ξ x j ω) x
      ((σ.take t).count x))) σ.length]
  apply Finset.sum_congr rfl
  intro t _
  simp [servedHeight, heightAt, opCount]

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_13 := @SkipListConc.chk_lemma_4_13
