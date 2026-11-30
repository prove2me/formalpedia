-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:17:21.273634+00:00
-- url     : https://prove2.me/submissions/fae09103-df1f-4631-9247-9d34170db836

import Mathlib
import Definitions.hex_f9.hex_37.Def_FacilityIncompatibilities_UniformMatroid_Compression

open FacilityIncompatibilities.UniformMatroid

namespace MS1L12

theorem one_pt {α : Type*} [Fintype α] [DecidableEq α] (h1 h2 : α → ℝ) (a : α)
    (heq : ∀ x, x ≠ a → h1 x = h2 x) : ∑ x, h1 x - h1 a = ∑ x, h2 x - h2 a := by
  rw [← Finset.add_sum_erase Finset.univ h1 (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ h2 (Finset.mem_univ a)]
  have : ∑ x ∈ Finset.univ.erase a, h1 x = ∑ x ∈ Finset.univ.erase a, h2 x :=
    Finset.sum_congr rfl (fun x hx => heq x (Finset.ne_of_mem_erase hx))
  rw [this]; ring

theorem two_pt {α : Type*} [Fintype α] [DecidableEq α] (h1 h2 : α → ℝ) (a b : α) (hab : a ≠ b)
    (heq : ∀ x, x ≠ a → x ≠ b → h1 x = h2 x) :
    ∑ x, h1 x - h1 a - h1 b = ∑ x, h2 x - h2 a - h2 b := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ h1 (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ h2 (Finset.mem_univ a),
    ← Finset.add_sum_erase _ h1 hb, ← Finset.add_sum_erase _ h2 hb]
  have : ∑ x ∈ (Finset.univ.erase a).erase b, h1 x = ∑ x ∈ (Finset.univ.erase a).erase b, h2 x :=
    Finset.sum_congr rfl (fun x hx => heq x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase hx))
  rw [this]; ring

theorem main {C F : Type*} [DecidableEq F] (I : Instance C F) (hI : I.Valid)
    (O S : Finset F) (h : O.card < S.card) :
    ∃ μ : F → F, I.IsMinInjection O S μ ∧ ∀ i ∈ S ∩ O, μ i = i := by
  classical
  have hnn : ∀ x y : F, 0 ≤ I.fdist x y := by
    intro x y
    have h1 := hI.d_triangle (Sum.inr x) (Sum.inr y) (Sum.inr x)
    rw [hI.d_self, hI.d_comm (Sum.inr y) (Sum.inr x)] at h1
    unfold Instance.fdist; linarith
  let cost : ({x // x ∈ O} → {x // x ∈ S}) → ℝ := fun φ => ∑ o : {x // x ∈ O}, I.fdist (o : F) (φ o : F)
  let fixc : ({x // x ∈ O} → {x // x ∈ S}) → ℕ :=
    fun φ => (Finset.univ.filter (fun o : {x // x ∈ O} => (φ o : F) = o)).card
  let injs := Finset.univ.filter (fun φ : {x // x ∈ O} → {x // x ∈ S} => Function.Injective φ)
  have hne : injs.Nonempty := by
    have : Nonempty ({x // x ∈ O} ↪ {x // x ∈ S}) :=
      Function.Embedding.nonempty_of_card_le (by simp; omega)
    obtain ⟨e⟩ := this
    exact ⟨e, by simp [injs, e.injective]⟩
  obtain ⟨φ0, hφ0, hmin0⟩ := Finset.exists_min_image injs cost hne
  let B := injs.filter (fun φ => cost φ = cost φ0)
  have hBne : B.Nonempty := ⟨φ0, by simp [B, hφ0]⟩
  obtain ⟨φ, hφB, hmax⟩ := Finset.exists_max_image B fixc hBne
  have hφinj : Function.Injective φ := by
    simp only [B, injs, Finset.mem_filter, Finset.mem_univ, true_and] at hφB; exact hφB.1
  have hφc : cost φ = cost φ0 := by
    simp only [B, Finset.mem_filter] at hφB; exact hφB.2
  -- any injective φ' with cost ≤ cost φ0 is in B
  have inB : ∀ φ' : {x // x ∈ O} → {x // x ∈ S}, Function.Injective φ' → cost φ' ≤ cost φ0 →
      φ' ∈ B := by
    intro φ' hi hc
    have h1 : φ' ∈ injs := by simp [injs, hi]
    have := hmin0 φ' h1
    simp only [B, Finset.mem_filter]; exact ⟨h1, le_antisymm hc this⟩
  let μ : F → F := fun x => if hx : x ∈ O then (φ ⟨x, hx⟩ : F) else x
  have hμO : ∀ o : {x // x ∈ O}, μ o = φ o := by intro o; simp [μ, o.2]
  refine ⟨μ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro o ho; rw [hμO ⟨o, ho⟩]; exact (φ ⟨o, ho⟩).2
  · intro x hx y hy hxy
    have := hμO ⟨x, hx⟩; have h2 := hμO ⟨y, hy⟩
    simp only at this h2
    rw [this, h2] at hxy
    have := hφinj (Subtype.ext hxy)
    simpa using this
  · intro μ' hmaps hinj
    let ψ : {x // x ∈ O} → {x // x ∈ S} := fun o => ⟨μ' o, hmaps o o.2⟩
    have hψ : Function.Injective ψ := by
      intro x y hxy
      have : μ' x = μ' y := congrArg Subtype.val hxy
      exact Subtype.ext (hinj x.2 y.2 this)
    have hle := hmin0 ψ (by simp [injs, hψ])
    have e1 : ∑ o ∈ O, I.fdist o (μ o) = cost φ := by
      rw [← Finset.sum_coe_sort O]
      exact Finset.sum_congr rfl (fun o _ => by rw [hμO o])
    have e2 : ∑ o ∈ O, I.fdist o (μ' o) = cost ψ := by
      rw [← Finset.sum_coe_sort O]
    rw [e1, e2, hφc]; exact hle
  · intro i hi
    rw [Finset.mem_inter] at hi
    obtain ⟨hiS, hiO⟩ := hi
    let iO : {x // x ∈ O} := ⟨i, hiO⟩
    rw [hμO iO]
    by_contra hne
    have hfix_lt : ∀ φ' : {x // x ∈ O} → {x // x ∈ S},
        (∀ x, (φ x : F) = x → (φ' x : F) = x) → (φ' iO : F) = iO → fixc φ < fixc φ' := by
      intro φ' hsub hi'
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨iO, ?_, ?_⟩
        · simp [hi']
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hsub x hx
    by_cases hA : ∃ o, (φ o : F) = i
    · obtain ⟨o, ho⟩ := hA
      have hoi : o ≠ iO := by
        intro h; apply hne; rw [← h]; exact ho
      let φ' := φ ∘ Equiv.swap o iO
      have hφ'inj : Function.Injective φ' := hφinj.comp (Equiv.injective _)
      have hc : cost φ' ≤ cost φ0 := by
        rw [← hφc]
        have key := two_pt (fun x : {x // x ∈ O} => I.fdist (x : F) (φ' x : F)) (fun x : {x // x ∈ O} => I.fdist (x : F) (φ x : F)) o iO hoi
          (by intro x h1 h2; simp [φ', Equiv.swap_apply_of_ne_of_ne h1 h2])
        try simp only at key
        have h1 : φ' o = φ iO := by simp [φ']
        have h2 : φ' iO = φ o := by simp [φ']
        rw [h1, h2, ho] at key
        have tri := hI.d_triangle (Sum.inr (o : F)) (Sum.inr i) (Sum.inr (φ iO : F))
        have hii : I.fdist i i = 0 := hI.d_self _
        unfold Instance.fdist at hii key
        change ∑ x : {x // x ∈ O}, I.d (Sum.inr (x : F)) (Sum.inr (φ' x : F)) ≤ ∑ x : {x // x ∈ O}, I.d (Sum.inr (x : F)) (Sum.inr (φ x : F))
        simp only [iO] at key hii
        linarith
      have hlt := hfix_lt φ' (by
        intro x hx
        have hxo : x ≠ o := by intro h; rw [h, ho] at hx; exact hoi (Subtype.ext hx.symm)
        have hxi : x ≠ iO := by intro h; rw [h] at hx; exact hne hx
        simp [φ', Equiv.swap_apply_of_ne_of_ne hxo hxi, hx]) (by simp [φ', ho, iO])
      have := hmax φ' (inB φ' hφ'inj hc)
      omega
    · push Not at hA
      let φ' := Function.update φ iO ⟨i, hiS⟩
      have hφ'inj : Function.Injective φ' := by
        intro x y hxy
        by_cases hx : x = iO <;> by_cases hy : y = iO
        · rw [hx, hy]
        · simp only [φ', hx, Function.update_self, Function.update_of_ne hy] at hxy
          exact absurd (congrArg Subtype.val hxy).symm (hA y)
        · simp only [φ', hy, Function.update_self, Function.update_of_ne hx] at hxy
          exact absurd (congrArg Subtype.val hxy) (hA x)
        · simp only [φ', Function.update_of_ne hx, Function.update_of_ne hy] at hxy
          exact hφinj hxy
      have hc : cost φ' ≤ cost φ0 := by
        rw [← hφc]
        have key := one_pt (fun x : {x // x ∈ O} => I.fdist (x : F) (φ' x : F)) (fun x : {x // x ∈ O} => I.fdist (x : F) (φ x : F)) iO
          (by intro x h1; simp [φ', Function.update_of_ne h1])
        try simp only at key
        have h1 : φ' iO = ⟨i, hiS⟩ := by simp [φ']
        rw [h1] at key
        have hii : I.fdist i i = 0 := hI.d_self _
        have := hnn i (φ iO)
        change ∑ x : {x // x ∈ O}, I.fdist (x : F) (φ' x : F) ≤ ∑ x : {x // x ∈ O}, I.fdist (x : F) (φ x : F)
        simp only [iO] at key hii this
        linarith
      have hlt := hfix_lt φ' (by
        intro x hx
        have hxi : x ≠ iO := by intro h; rw [h] at hx; exact hne hx
        simp [φ', Function.update_of_ne hxi, hx]) (by simp [φ', iO])
      have := hmax φ' (inB φ' hφ'inj hc)
      omega

end MS1L12

theorem solution {C F : Type*} [DecidableEq F] (I : Instance C F) (hI : I.Valid)
    (O S : Finset F) (h : O.card < S.card) :
    ∃ μ : F → F, I.IsMinInjection O S μ ∧ ∀ i ∈ S ∩ O, μ i = i :=
  MS1L12.main I hI O S h
