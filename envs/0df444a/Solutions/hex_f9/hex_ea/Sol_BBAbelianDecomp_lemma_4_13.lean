-- Prove2me | solution 1 for BBAbelianDecomp.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:15:29.037418+00:00
-- url     : https://prove2.me/submissions/118c88eb-2633-4185-9e36-54d8b3e383d5

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

open BBAbelianDecomp

namespace P2M_f9ea48b6

lemma addChar_map_sum {G ι : Type*} [AddCommGroup G] (χ : AddChar G ℂ) (s : Finset ι)
    (f : ι → G) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma fchi_eq {G : Type*} [AddCommGroup G] {d b : ℕ} (χ : AddChar G ℂ) (h : ℕ)
    (g : Fin d → G) (w : Fin b → G) :
    Fchi χ h g w = ∑ z ∈ box (Fin d ⊕ Fin b) h, χ (∑ k, z k • Sum.elim g w k) := by
  classical
  have h1 : Fchi χ h g w = ∏ k : Fin d ⊕ Fin b,
      ∑ v ∈ Finset.Icc (-(h : ℤ)) h, (χ (Sum.elim g w k)) ^ v := by
    rw [Fintype.prod_sum_type]; rfl
  rw [h1, Finset.prod_univ_sum]
  unfold box
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [addChar_map_sum]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [AddChar.map_zsmul_eq_zpow]

/-- Closure of `charA` under multiplication. -/
lemma charA_mul {G : Type*} [AddCommGroup G] (M : ℕ) (K : AddSubgroup G)
    {χ₁ χ₂ : AddChar G ℂ} (h₁ : χ₁ ∈ charA M K) (h₂ : χ₂ ∈ charA M K) :
    χ₁ * χ₂ ∈ charA M K := by
  obtain ⟨ψ₁, hψ₁K, hψ₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂K, hψ₂⟩ := h₂
  refine ⟨ψ₁ * ψ₂, fun x hx => ?_, fun g => ?_⟩
  · rw [AddChar.mul_apply, hψ₁K x hx, hψ₂K x hx, mul_one]
  · rw [AddChar.mul_apply, AddChar.mul_apply, hψ₁ g, hψ₂ g]

/-- Closure of `charA` under inversion. -/
lemma charA_inv {G : Type*} [AddCommGroup G] (M : ℕ) (K : AddSubgroup G)
    {χ : AddChar G ℂ} (h : χ ∈ charA M K) : χ⁻¹ ∈ charA M K := by
  obtain ⟨ψ, hψK, hψ⟩ := h
  refine ⟨ψ⁻¹, fun x hx => ?_, fun g => ?_⟩
  · rw [AddChar.inv_apply]
    apply hψK
    simpa using K.neg_mem hx
  · rw [AddChar.inv_apply, AddChar.inv_apply, hψ (-g)]
    congr 1
    ext
    simp

lemma charA_apply_of_mem {G : Type*} [AddCommGroup G] (M : ℕ) (K : AddSubgroup G)
    {χ : AddChar G ℂ} (h : χ ∈ charA M K) {x : G} (hx : M • x ∈ K) : χ x = 1 := by
  obtain ⟨ψ, hψK, hψ⟩ := h
  rw [hψ x]
  exact hψK _ hx

lemma charA_exists_ne {G : Type*} [AddCommGroup G] [Fintype G] (M : ℕ) (K : AddSubgroup G)
    {x : G} (hx : M • x ∉ K) : ∃ χ ∈ charA M K, χ x ≠ 1 := by
  set H := multSub G M with hH
  set K'' : AddSubgroup H := K.addSubgroupOf H with hK''
  let y : H := ⟨M • x, ⟨x, rfl⟩⟩
  have hy : (QuotientAddGroup.mk y : H ⧸ K'') ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    simpa [K'', AddSubgroup.mem_addSubgroupOf, y] using hx
  obtain ⟨φ, hφ⟩ := (AddChar.exists_apply_ne_zero (α := H ⧸ K'')).2 hy
  let ψ : AddChar H ℂ := φ.compAddMonoidHom (QuotientAddGroup.mk' K'')
  let f : G →+ H := (nsmulAddMonoidHom M : G →+ G).rangeRestrict
  refine ⟨ψ.compAddMonoidHom f, ⟨ψ, fun z hz => ?_, fun g => ?_⟩, ?_⟩
  · simp only [ψ, AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply]
    have : (QuotientAddGroup.mk z : H ⧸ K'') = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      simpa [K'', AddSubgroup.mem_addSubgroupOf] using hz
    rw [this, AddChar.map_zero_eq_one]
  · rfl
  · exact hφ

open Classical in
lemma charA_sum {G : Type*} [AddCommGroup G] [Fintype G] (M : ℕ) (K : AddSubgroup G)
    (F : Finset (AddChar G ℂ)) (hF : ∀ χ, χ ∈ F ↔ χ ∈ charA M K) (x : G) :
    ∑ χ ∈ F, χ x = if M • x ∈ K then (F.card : ℂ) else 0 := by
  classical
  split_ifs with hx
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun χ hχ => ?_)
    rw [charA_apply_of_mem M K ((hF χ).1 hχ) hx, Nat.cast_one]
  · obtain ⟨χ₀, hχ₀A, hχ₀x⟩ := charA_exists_ne M K hx
    have key : ∑ χ ∈ F, χ x = χ₀ x * ∑ χ ∈ F, χ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij' (fun χ _ => χ₀⁻¹ * χ) (fun χ _ => χ₀ * χ) ?_ ?_ ?_ ?_ ?_
      · intro χ hχ
        exact (hF _).2 (charA_mul M K (charA_inv M K hχ₀A) ((hF χ).1 hχ))
      · intro χ hχ
        exact (hF _).2 (charA_mul M K hχ₀A ((hF χ).1 hχ))
      · intro χ _
        simp
      · intro χ _
        simp
      · intro χ _
        rw [← AddChar.mul_apply, mul_inv_cancel_left]
    have h1 : (1 - χ₀ x) * ∑ χ ∈ F, χ x = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 h2).symm hχ₀x
    · exact h2

end P2M_f9ea48b6

open P2M_f9ea48b6 in
open Classical in
theorem solution (G : Type*) [AddCommGroup G] [Fintype G] (K : AddSubgroup G) (d b M h : ℕ)
    (hd : 1 ≤ d) (hM : 1 ≤ M) (hh : 1 ≤ h) (g : Fin d → G) (w : Fin b → G) :
    ((((box (Fin d ⊕ Fin b) h).filter fun z => z ∈ LM M K g w).card : ℕ) : ℂ) =
      (1 / ((charA (G := G) M K).ncard : ℂ)) * ∑ᶠ χ ∈ charA (G := G) M K, Fchi χ h g w := by
  set F : Finset (AddChar G ℂ) := Finset.univ.filter (fun χ => χ ∈ charA (G := G) M K) with hFdef
  have hF : ∀ χ, χ ∈ F ↔ χ ∈ charA (G := G) M K := by intro χ; simp [F]
  have hAF : charA (G := G) M K = (F : Set (AddChar G ℂ)) := by ext χ; simp [F]
  rw [hAF, finsum_mem_coe_finset, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl (fun χ _ => fchi_eq χ h g w), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun z _ => charA_sum M K F hF _)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hFpos : (F.card : ℂ) ≠ 0 := by
    have : (0 : AddChar G ℂ) ∈ F := (hF 0).2 ⟨0, fun _ _ => rfl, fun _ => rfl⟩
    exact_mod_cast (Finset.card_pos.2 ⟨0, this⟩).ne'
  have hfilter : ((box (Fin d ⊕ Fin b) h).filter fun z => z ∈ LM M K g w) =
      (box (Fin d ⊕ Fin b) h).filter (fun z => M • ∑ k, z k • Sum.elim g w k ∈ K) := by
    apply Finset.filter_congr
    intro z _
    show (∑ k, z k • (M • Sum.elim g w k)) ∈ K ↔ _
    rw [Finset.smul_sum]
    simp_rw [smul_comm (z _) M]
  rw [hfilter]
  field_simp
