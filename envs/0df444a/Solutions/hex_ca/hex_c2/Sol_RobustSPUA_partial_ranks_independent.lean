-- Prove2me | solution 1 for RobustSPUA.partial_ranks_independent
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:38:36.803042+00:00
-- url     : https://prove2.me/submissions/9aba39fe-9e1c-4f0a-9cc6-06812b7a1794

import Mathlib
import Definitions.hex_f7.hex_8b.Def_RobustSPUA_Model

open Finset

namespace RobustSPUA.PRI

/-- Admissible partial-rank vectors. -/
def adm (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun t : Fin n => Icc 1 (t.val + 1))

lemma card_adm (n : ℕ) : (adm n).card = n.factorial := by
  rw [adm, Fintype.card_piFinset]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n, Finset.prod_range_add_one_eq_factorial]

lemma val_eq_card {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    (π v).val = (univ.filter (fun u : Fin n => π u < π v)).card := by
  rw [← Fin.card_Iio]
  symm
  refine Finset.card_nbij' (fun u => π u) (fun x => π.symm x) ?_ ?_ ?_ ?_ <;> intro x hx <;>
    simp_all

lemma partialRank_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (t : Fin n) :
    partialRank π t ∈ Icc 1 (t.val + 1) := by
  rw [mem_Icc, partialRank]
  refine ⟨by omega, ?_⟩
  have : (univ.filter (fun u : Fin n => u < t ∧ π u < π t)).card ≤ (Iio t).card :=
    card_le_card (fun u hu => by simp at hu ⊢; exact hu.1)
  rw [Fin.card_Iio] at this
  omega

lemma flip_iff {n : ℕ} (π τ : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b)
    (h : π b < π a ↔ τ b < τ a) : (π a < π b ↔ τ a < τ b) := by
  have h1 : π a ≠ π b := π.injective.ne hab
  have h2 : τ a ≠ τ b := τ.injective.ne hab
  constructor
  · intro x
    rcases lt_or_gt_of_ne h2 with y | y
    · exact y
    · exact absurd (h.mpr y) (lt_asymm x)
  · intro x
    rcases lt_or_gt_of_ne h1 with y | y
    · exact y
    · exact absurd (h.mp y) (lt_asymm x)

lemma step {n : ℕ} (π τ : Equiv.Perm (Fin n)) (t : Fin n)
    (pair : ∀ a b : Fin n, a < t → b < t → (π a < π b ↔ τ a < τ b))
    (hc : partialRank π t = partialRank τ t) (u : Fin n) (hut : u < t) (hu : π u < π t) :
    τ u < τ t := by
  by_contra hn
  have hne : τ u ≠ τ t := τ.injective.ne (ne_of_lt hut)
  have hlt : τ t < τ u := lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hne)
  unfold partialRank at hc
  have hsub1 : (univ.filter (fun w : Fin n => w < t ∧ τ w < τ t)) ⊆
      (univ.filter (fun w : Fin n => w < t ∧ π w < π u)) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, (pair w u hw.1 hut).mpr (hw.2.trans hlt)⟩
  have hsub2 : (univ.filter (fun w : Fin n => w < t ∧ π w < π u)) ⊂
      (univ.filter (fun w : Fin n => w < t ∧ π w < π t)) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [hut, hu], by simp⟩
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨hw.1, hw.2.trans hu⟩
  have := lt_of_le_of_lt (card_le_card hsub1) (card_lt_card hsub2)
  omega

lemma code_inj {n : ℕ} (π τ : Equiv.Perm (Fin n))
    (h : ∀ t, partialRank π t = partialRank τ t) : π = τ := by
  have key : ∀ t : Fin n, ∀ u < t, (π u < π t ↔ τ u < τ t) := by
    intro t
    induction t using WellFoundedLT.induction with
    | _ t ih =>
    have pair : ∀ a b : Fin n, a < t → b < t → (π a < π b ↔ τ a < τ b) := by
      intro a b ha hb
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact ih b hb a hab
      · simp
      · exact flip_iff π τ (ne_of_gt hab) (ih a ha b hab)
    intro u hut
    exact ⟨step π τ t pair (h t) u hut,
      step τ π t (fun a b ha hb => (pair a b ha hb).symm) (h t).symm u hut⟩
  ext v
  rw [val_eq_card π v, val_eq_card τ v]
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  rcases lt_trichotomy u v with huv | rfl | huv
  · exact key v u huv
  · simp
  · exact flip_iff π τ (ne_of_gt huv) (key u v huv)

lemma mem_adm {n : ℕ} {r : Fin n → ℕ} : r ∈ adm n ↔ ∀ t : Fin n, 1 ≤ r t ∧ r t ≤ t.val + 1 := by
  simp [adm, Fintype.mem_piFinset]

lemma code_inj' (n : ℕ) :
    Function.Injective (fun (π : Equiv.Perm (Fin n)) (t : Fin n) => partialRank π t) :=
  fun a b h => code_inj a b (fun t => congrFun h t)

lemma image_code (n : ℕ) :
    univ.image (fun (π : Equiv.Perm (Fin n)) (t : Fin n) => partialRank π t) = adm n := by
  apply eq_of_subset_of_card_le
  · intro r hr
    simp only [mem_image, mem_univ, true_and] at hr
    obtain ⟨π, rfl⟩ := hr
    rw [mem_adm]
    intro t
    exact mem_Icc.mp (partialRank_mem π t)
  · rw [card_adm, card_image_of_injective _ (code_inj' n), card_univ, Fintype.card_perm,
      Fintype.card_fin]

lemma card_filter_code (n : ℕ) (Q : (Fin n → ℕ) → Prop) [DecidablePred Q] :
    (univ.filter (fun π : Equiv.Perm (Fin n) => Q (fun t => partialRank π t))).card =
      ((adm n).filter Q).card := by
  rw [← image_code, filter_image, card_image_of_injective _ (code_inj' n)]

lemma update_mem_adm {n : ℕ} {r : Fin n → ℕ} (hr : r ∈ adm n) (u : Fin n) {b : ℕ}
    (hb : b ∈ Icc 1 (u.val + 1)) : Function.update r u b ∈ adm n := by
  rw [mem_adm] at hr ⊢
  intro t
  by_cases h : t = u
  · subst h; simpa using mem_Icc.mp hb
  · rw [Function.update_of_ne h]; exact hr t

lemma fiber_eq {n : ℕ} (u : Fin n) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ r x, P (Function.update r u x) ↔ P r) (b b' : ℕ)
    (hb : b ∈ Icc 1 (u.val + 1)) (hb' : b' ∈ Icc 1 (u.val + 1)) :
    ((adm n).filter (fun r => P r ∧ r u = b)).card =
      ((adm n).filter (fun r => P r ∧ r u = b')).card := by
  refine card_nbij' (fun r => Function.update r u b') (fun r => Function.update r u b)
    ?_ ?_ ?_ ?_
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq] at hr ⊢
    exact ⟨update_mem_adm hr.1 u hb', (hP r b').mpr hr.2.1, by simp⟩
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq] at hr ⊢
    exact ⟨update_mem_adm hr.1 u hb, (hP r b).mpr hr.2.1, by simp⟩
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq] at hr
    simp [← hr.2.2]
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq] at hr
    simp [← hr.2.2]

lemma card_eq_mul {n : ℕ} (u : Fin n) (P : (Fin n → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ r x, P (Function.update r u x) ↔ P r) (b : ℕ) (hb : b ∈ Icc 1 (u.val + 1)) :
    ((adm n).filter P).card = (u.val + 1) * ((adm n).filter (fun r => P r ∧ r u = b)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun r => r u) (t := Icc 1 (u.val + 1))]
  · rw [sum_const_nat (m := ((adm n).filter (fun r => P r ∧ r u = b)).card)
      (fun b' hb' => by rw [filter_filter]; exact fiber_eq u P hP b' b hb' hb)]
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  · intro r hr
    have hr' := (mem_filter.mp (Finset.mem_coe.mp hr)).1
    rw [mem_adm] at hr'
    exact Finset.mem_coe.mpr (mem_Icc.mpr (hr' u))

end RobustSPUA.PRI

open RobustSPUA RobustSPUA.PRI in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ r : Fin n → ℕ, (∀ t : Fin n, 1 ≤ r t ∧ r t ≤ t.val + 1) →
      (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ t, partialRank π t = r t)).card = 1) ∧
    (∀ t u : Fin n, u.val = t.val + 1 → ∀ s ∈ Icc 1 (t.val + 1), ∀ σ ∈ Icc 1 (u.val + 1),
      ((univ.filter (fun π : Equiv.Perm (Fin n) =>
          partialRank π t = s ∧ partialRank π u = σ)).card : ℝ) /
        ((univ.filter (fun π : Equiv.Perm (Fin n) => partialRank π t = s)).card : ℝ) =
          1 / ((t.val : ℝ) + 2) ∧
      ((univ.filter (fun π : Equiv.Perm (Fin n) => partialRank π u = σ)).card : ℝ) /
        (n.factorial : ℝ) = 1 / ((t.val : ℝ) + 2)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro r hr
    have hmem : r ∈ adm n := mem_adm.mpr hr
    have := card_filter_code n (fun c => ∀ t, c t = r t)
    simp only at this
    rw [this]
    have : (adm n).filter (fun c => ∀ t, c t = r t) = {r} := by
      ext c
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact funext h
      · rintro rfl; exact ⟨hmem, fun _ => rfl⟩
    rw [this, card_singleton]
  · intro t u hu s hs σ hσ
    have hut : t ≠ u := by intro h; rw [h] at hu; omega
    have hP1 : ∀ (r : Fin n → ℕ) x, (Function.update r u x) t = s ↔ r t = s := by
      intro r x; rw [Function.update_of_ne hut]
    have e1 := card_filter_code n (fun c => c t = s ∧ c u = σ)
    have e2 := card_filter_code n (fun c => c t = s)
    have e3 := card_filter_code n (fun c => c u = σ)
    simp only at e1 e2 e3
    rw [e1, e2, e3]
    have m1 := card_eq_mul u (fun r => r t = s) hP1 σ hσ
    have m2 := card_eq_mul u (fun _ => True) (by simp) σ hσ
    have m3 := card_eq_mul t (fun _ => True) (by simp) s hs
    simp only [true_and, filter_true, card_adm] at m1 m2 m3
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hW : (((adm n).filter (fun r => r t = s)).card : ℝ) ≠ 0 := by
      intro h
      apply hf
      rw [m3]; push_cast; rw [h, mul_zero]
    have hX : (((adm n).filter (fun r => r t = s ∧ r u = σ)).card : ℝ) ≠ 0 := by
      intro h
      apply hW
      rw [m1]; push_cast; rw [h, mul_zero]
    have hZ : (((adm n).filter (fun r => r u = σ)).card : ℝ) ≠ 0 := by
      intro h
      apply hf
      rw [m2]; push_cast; rw [h, mul_zero]
    have hu' : ((u.val : ℝ) + 1) = (t.val : ℝ) + 2 := by
      rw [hu]; push_cast; ring
    constructor
    · rw [m1]; push_cast; rw [hu']
      field_simp
    · rw [m2]; push_cast; rw [hu']
      field_simp
