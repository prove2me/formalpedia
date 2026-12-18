-- Prove2me | solution 1 for UnionShapley.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T08:40:06.841112+00:00
-- url     : https://prove2.me/submissions/4dc69e4c-24c6-4d80-b546-d6c140eb388b

import Mathlib
import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

open UnionShapley Finset

namespace USP1

variable (ψ : PlayerValue)

/-- The Hart–Mas-Colell potential built by peeling the least player. -/
noncomputable def pot (v : Game) (N : Finset ℕ) : ℝ :=
  if h : N.Nonempty then
    pot v (N.erase (N.min' h)) + ψ N v (N.min' h)
  else 0
termination_by N.card
decreasing_by exact Finset.card_erase_lt_of_mem (N.min'_mem h)

lemma pot_empty (v : Game) : pot ψ v ∅ = 0 := by
  rw [pot]
  simp

lemma pot_min (v : Game) (N : Finset ℕ) (h : N.Nonempty) :
    pot ψ v N = pot ψ v (N.erase (N.min' h)) + ψ N v (N.min' h) := by
  rw [pot]
  simp [h]

lemma restrict_restrict {A B : Finset ℕ} (hAB : A ⊆ B) (v : Game) :
    restrictGame A (restrictGame B v) = restrictGame A v := by
  cases v with
  | mk w hw =>
    simp only [restrictGame, Game.mk.injEq]
    funext T
    rw [Finset.inter_assoc, Finset.inter_eq_left.2 hAB]

/-- `ψ` only sees the game on subsets of the player set. -/
lemma psi_congr (M : Finset ℕ) (v w : Game) (h : ∀ T ⊆ M, v T = w T) (i : ℕ) :
    ψ M v i = ψ M w i := by
  have hr : restrictGame M v = restrictGame M w := by
    cases v with
    | mk a ha =>
      cases w with
      | mk b hb =>
        simp only [restrictGame, Game.mk.injEq]
        funext T
        exact h (T ∩ M) Finset.inter_subset_right
  rw [ψ.is_local M v i, ψ.is_local M w i, hr]

lemma pot_congr : ∀ (n : ℕ) (M : Finset ℕ), M.card = n → ∀ v w : Game,
    (∀ T ⊆ M, v T = w T) → pot ψ v M = pot ψ w M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM v w h
    rcases M.eq_empty_or_nonempty with rfl | hne
    · rw [pot_empty, pot_empty]
    · rw [pot_min ψ v M hne, pot_min ψ w M hne]
      have hcard : (M.erase (M.min' hne)).card < n := by
        rw [← hM]
        exact Finset.card_erase_lt_of_mem (M.min'_mem hne)
      rw [ih _ hcard _ rfl v w (fun T hT => h T (hT.trans (Finset.erase_subset _ _))),
        psi_congr ψ M v w h]

lemma pot_restrict (v : Game) (N M : Finset ℕ) (hMN : M ⊆ N) :
    pot ψ (restrictGame N v) M = pot ψ v M := by
  refine pot_congr ψ M.card M rfl _ _ fun T hT => ?_
  show v (T ∩ N) = v T
  rw [Finset.inter_eq_left.2 (hT.trans hMN)]

lemma sdiff_erase_of_mem {N P : Finset ℕ} {a : ℕ} (ha : a ∈ P) :
    N \ P = (N.erase a) \ (P.erase a) := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp [mem_sdiff, mem_erase, ha]
  · simp [mem_sdiff, mem_erase, hxa]

lemma predecessors_erase (S : Finset ℕ) (rank : ℕ → ℕ) (a i : ℕ) :
    predecessors (S.erase a) rank i = (predecessors S rank i).erase a := by
  ext x
  simp only [predecessors, mem_filter, mem_erase]
  tauto

section BC
variable (hBC : PlayerBalancedContributions ψ)
include hBC

lemma key : ∀ (n : ℕ) (N : Finset ℕ), N.card = n → ∀ (v : Game) (i : ℕ), i ∈ N →
    pot ψ v N = pot ψ v (N.erase i) + ψ N v i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN v i hi
    have hne : N.Nonempty := ⟨i, hi⟩
    set m := N.min' hne with hm
    have hmN : m ∈ N := N.min'_mem hne
    by_cases him : i = m
    · subst him
      exact pot_min ψ v N hne
    · have hiem : i ∈ N.erase m := mem_erase.2 ⟨him, hi⟩
      have hmei : m ∈ N.erase i := mem_erase.2 ⟨fun h => him h.symm, hmN⟩
      have hc1 : (N.erase m).card < n := by
        rw [← hN]; exact Finset.card_erase_lt_of_mem hmN
      have hc2 : (N.erase i).card < n := by
        rw [← hN]; exact Finset.card_erase_lt_of_mem hi
      have e1 := ih _ hc1 (N.erase m) rfl v i hiem
      have e2 := ih _ hc2 (N.erase i) rfl v m hmei
      have e3 : (N.erase m).erase i = (N.erase i).erase m := Finset.erase_right_comm
      have ebc := hBC N v i m hi hmN him
      rw [← ψ.is_local (N.erase m) v i, ← ψ.is_local (N.erase i) v m] at ebc
      rw [pot_min ψ v N hne, ← hm, e1, e3, e2]
      linarith

lemma seq_sum : ∀ (n : ℕ) (S : Finset ℕ), S.card = n → ∀ (N : Finset ℕ), S ⊆ N →
    ∀ (v : Game) (rank : ℕ → ℕ), IsOrderOn S rank →
      ∑ i ∈ S, ψ (N \ predecessors S rank i) v i = pot ψ v N - pot ψ v (N \ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS N hSN v rank hord
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨a, haS, hamin⟩ := S.exists_min_image rank hne
    have hlt : ∀ i ∈ S, i ≠ a → rank a < rank i := by
      intro i hi hia
      rcases lt_or_eq_of_le (hamin i hi) with h | h
      · exact h
      · exact absurd (hord a haS i hi h) (fun hc => hia hc.symm)
    have hpa : predecessors S rank a = ∅ := by
      ext x
      simp only [predecessors, mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hxa
      exact absurd (hamin x hx) (not_le.2 hxa)
    have haP : ∀ i ∈ S.erase a, a ∈ predecessors S rank i := by
      intro i hi
      obtain ⟨hia, hiS⟩ := mem_erase.1 hi
      exact mem_filter.2 ⟨haS, hlt i hiS hia⟩
    have hpi : ∀ i ∈ S.erase a, N \ predecessors S rank i
        = (N.erase a) \ predecessors (S.erase a) rank i := by
      intro i hi
      rw [predecessors_erase]
      exact sdiff_erase_of_mem (haP i hi)
    have hord' : IsOrderOn (S.erase a) rank := fun i hi j hj h =>
      hord i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) h
    have hcard : (S.erase a).card < n := by
      rw [← hS]; exact Finset.card_erase_lt_of_mem haS
    have hsub : S.erase a ⊆ N.erase a := fun x hx =>
      mem_erase.2 ⟨(mem_erase.1 hx).1, hSN (mem_of_mem_erase hx)⟩
    have hrec := ih _ hcard (S.erase a) rfl (N.erase a) hsub v rank hord'
    have hset : (N.erase a) \ (S.erase a) = N \ S := (sdiff_erase_of_mem haS).symm
    have hkey := key ψ hBC N.card N rfl v a (hSN haS)
    rw [← Finset.add_sum_erase S _ haS, hpa]
    rw [Finset.sum_congr rfl (fun i hi => by rw [hpi i hi]), hrec, hset]
    simp only [Finset.sdiff_empty]
    linarith

end BC
/-- The group value built from the potential. -/
noncomputable def phi : GroupValue where
  toFun N v S := pot ψ v N - pot ψ v (N \ S)
  is_local := by
    intro N v S
    rw [pot_restrict ψ v N N le_rfl, pot_restrict ψ v N (N \ S) sdiff_subset]

lemma phi_apply (v : Game) (N S : Finset ℕ) : phi ψ N v S = pot ψ v N - pot ψ v (N \ S) := rfl

lemma phi_seq (hBC : PlayerBalancedContributions ψ) : IsSequentialExtension (phi ψ) ψ := by
  intro N v S hSN hSne rank hord
  rw [phi_apply, ← seq_sum ψ hBC S.card S rfl N hSN v rank hord]
  exact Finset.sum_congr rfl fun i _ => ψ.is_local _ v i

lemma phi_unique (hBC : PlayerBalancedContributions ψ) :
    ∀ φ : GroupValue, IsSequentialExtension φ ψ → SameGroupValue φ (phi ψ) := by
  intro φ h N v S hSN hSne
  have hid : IsOrderOn S id := fun i _ j _ hij => hij
  rw [h N v S hSN hSne id hid, phi_seq ψ hBC N v S hSN hSne id hid]

end USP1

open USP1 in
theorem solution (ψ : PlayerValue) :
    PlayerBalancedContributions ψ ↔
      ExistsUniqueValue (fun φ => IsSequentialExtension φ ψ) := by
  classical
  constructor
  · intro hBC
    exact ⟨phi ψ, phi_seq ψ hBC, phi_unique ψ hBC⟩
  · rintro ⟨φ, hφ, -⟩
    intro N v i j hi hj hij
    have hS : ({i, j} : Finset ℕ) ⊆ N := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hi
      · rw [mem_singleton.1 hx]; exact hj
    have hSne : ({i, j} : Finset ℕ).Nonempty := ⟨i, mem_insert_self _ _⟩
    have ho1 : IsOrderOn {i, j} (fun x => if x = i then 0 else 1) := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · rfl
      · rw [mem_singleton.1 hb'] at hab ⊢
        simp [hij, Ne.symm hij] at hab
      · rw [mem_singleton.1 ha'] at hab ⊢
        simp [hij, Ne.symm hij] at hab
      · rw [mem_singleton.1 ha', mem_singleton.1 hb']
    have ho2 : IsOrderOn {i, j} (fun x => if x = j then 0 else 1) := by
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · rfl
      · rw [mem_singleton.1 hb'] at hab ⊢
        simp [hij, Ne.symm hij] at hab
      · rw [mem_singleton.1 ha'] at hab ⊢
        simp [hij, Ne.symm hij] at hab
      · rw [mem_singleton.1 ha', mem_singleton.1 hb']
    have p1i : predecessors {i, j} (fun x => if x = i then 0 else 1) i = ∅ := by
      ext x
      simp only [predecessors, mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      simp
    have p1j : predecessors {i, j} (fun x => if x = i then 0 else 1) j = {i} := by
      ext x
      simp only [predecessors, mem_filter, mem_insert, mem_singleton, if_neg (Ne.symm hij)]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact hx
        · rw [hx] at hlt; simp [Ne.symm hij] at hlt
      · rintro rfl
        exact ⟨Or.inl rfl, by simp⟩
    have p2j : predecessors {i, j} (fun x => if x = j then 0 else 1) j = ∅ := by
      ext x
      simp only [predecessors, mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      simp
    have p2i : predecessors {i, j} (fun x => if x = j then 0 else 1) i = {j} := by
      ext x
      simp only [predecessors, mem_filter, mem_insert, mem_singleton, if_neg hij]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · rw [hx] at hlt; simp [hij] at hlt
        · exact hx
      · rintro rfl
        exact ⟨Or.inr rfl, by simp⟩
    have e1 := hφ N v {i, j} hS hSne _ ho1
    have e2 := hφ N v {i, j} hS hSne _ ho2
    rw [Finset.sum_pair hij, p1i, p1j, Finset.sdiff_empty,
      Finset.sdiff_singleton_eq_erase] at e1
    rw [Finset.sum_pair hij, p2i, p2j, Finset.sdiff_empty,
      Finset.sdiff_singleton_eq_erase] at e2
    rw [← ψ.is_local N v i, ← ψ.is_local (N.erase i) v j] at e1
    rw [← ψ.is_local N v j, ← ψ.is_local (N.erase j) v i] at e2
    rw [← ψ.is_local (N.erase j) v i, ← ψ.is_local (N.erase i) v j]
    rw [e1] at e2
    linarith
