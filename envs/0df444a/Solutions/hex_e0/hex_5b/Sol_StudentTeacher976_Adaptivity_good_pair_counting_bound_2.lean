-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.good_pair_counting_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:05:39.637326+00:00
-- url     : https://prove2.me/submissions/a43d2cdf-1e98-4802-9838-07d2aa992444

import Theorems.hex_a7.hex_cf.Thm_StudentTeacher976_Adaptivity_unique_good_pair_counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option autoImplicit false
open scoped BigOperators Classical
open StudentTeacher976.Adaptivity

theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0 < k) (G : Finset α → α → Prop)
    (hgood : ∀ V ⊆ U, V.card = k → ∃ x ∈ V, G (V.erase x) x) :
    U.card.choose k ≤ ∑ S ∈ U.powersetCard (k - 1),
      (U.filter fun x => x ∉ S ∧ G S x).card  := by
  classical
  let pick : (V : Finset α) → V ∈ U.powersetCard k → α := fun V hV =>
    Classical.choose (hgood V (Finset.mem_powersetCard.mp hV).1
      (Finset.mem_powersetCard.mp hV).2)
  have pick_good (V : Finset α) (hV : V ∈ U.powersetCard k) :
      pick V hV ∈ V ∧ G (V.erase (pick V hV)) (pick V hV) := by
    exact Classical.choose_spec (hgood V (Finset.mem_powersetCard.mp hV).1
      (Finset.mem_powersetCard.mp hV).2)
  let H : Finset α → α → Prop := fun S x =>
    ∃ hV : insert x S ∈ U.powersetCard k,
      pick (insert x S) hV = x ∧ G S x
  have hunique : ∀ V ⊆ U, V.card = k → ∃! x, x ∈ V ∧ H (V.erase x) x := by
    intro V hVU hVk
    let hV : V ∈ U.powersetCard k := Finset.mem_powersetCard.mpr ⟨hVU,hVk⟩
    let x := pick V hV
    obtain ⟨hx,hG⟩ := pick_good V hV
    refine ⟨x,⟨hx,?_⟩,?_⟩
    · change ∃ h : insert x (V.erase x) ∈ U.powersetCard k,
        pick (insert x (V.erase x)) h = x ∧ G (V.erase x) x
      rw [Finset.insert_erase hx]
      exact ⟨hV,rfl,hG⟩
    · intro y hy
      obtain ⟨hyV,hyH⟩ := hy
      change ∃ h : insert y (V.erase y) ∈ U.powersetCard k,
        pick (insert y (V.erase y)) h = y ∧ G (V.erase y) y at hyH
      rw [Finset.insert_erase hyV] at hyH
      obtain ⟨h,hy,_⟩ := hyH
      exact hy.symm
  have hexact := unique_good_pair_counting U k hk H hunique
  rw [hexact]
  apply Finset.sum_le_sum
  intro S hS
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  obtain ⟨hxU,hxS,hH⟩ := hx
  exact ⟨hxU,hxS,hH.choose_spec.2⟩
