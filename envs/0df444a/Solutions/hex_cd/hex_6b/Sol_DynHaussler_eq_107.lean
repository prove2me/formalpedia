-- Prove2me | solution 1 for DynHaussler.eq_107
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T14:29:34.571475+00:00
-- url     : https://prove2.me/submissions/6c0491c8-a9c8-494b-ab46-65172d84ae82

import Mathlib
import Definitions.hex_e1.hex_40.Def_DynHaussler_hypClass

set_option autoImplicit false

namespace DHAux

open DynHaussler
open Classical

noncomputable def Φ {F : Type*} [Field F] {d : ℕ} (p : (Fin d → F) × F) : (Fin d → F) → ℝ :=
  fun x => if ∑ j, p.1 j * x j = p.2 then 1 else 0

lemma sum_single {F : Type*} [Field F] {d : ℕ} (a : Fin d → F) (i : Fin d) (t : F) :
    ∑ j, a j * (Pi.single i t : Fin d → F) j = a i * t := by
  simp [Pi.single_apply]

lemma Φ_eq_imp {F : Type*} [Field F] {d : ℕ} {a a' : Fin d → F} {b b' : F} (ha : a ≠ 0)
    (ha' : a' ≠ 0) (h : Φ (a, b) = Φ (a', b')) :
    ∃ c : Fˣ, a' = (c : F) • a ∧ b' = (c : F) * b := by
  have hiff : ∀ x : Fin d → F, (∑ j, a j * x j = b) ↔ (∑ j, a' j * x j = b') := by
    intro x
    have hx := congrFun h x
    simp only [Φ] at hx
    by_cases h1 : ∑ j, a j * x j = b <;> by_cases h2 : ∑ j, a' j * x j = b' <;>
      simp [h1, h2] at hx ⊢
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact ha (funext hc)
  have hx0 : ∑ j, a j * (Pi.single i (b / a i) : Fin d → F) j = b := by
    rw [sum_single]
    field_simp
  have h3 := (hiff _).mp hx0
  have hker : ∀ v : Fin d → F, ∑ j, a j * v j = 0 → ∑ j, a' j * v j = 0 := by
    intro v hv
    have h1 : ∑ j, a j * ((Pi.single i (b / a i) : Fin d → F) + v) j = b := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hx0, hv, add_zero]
    have h2 := (hiff _).mp h1
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at h2
    rw [h3] at h2
    exact add_eq_left.mp h2
  have hcoef : ∀ j, a' j = (a' i / a i) * a j := by
    intro j
    have h1 := hker ((Pi.single j 1 : Fin d → F) - Pi.single i (a j / a i)) (by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [sum_single, sum_single]
      first | (field_simp; ring) | field_simp)
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1
    rw [sum_single, sum_single] at h1
    have h4 := sub_eq_zero.mp h1
    rw [mul_one] at h4
    rw [h4]
    first | (field_simp; ring) | field_simp
  have hc : a' i / a i ≠ 0 := by
    intro h0
    apply ha'
    funext j
    rw [hcoef j, h0, zero_mul]
    rfl
  refine ⟨Units.mk0 _ hc, ?_, ?_⟩
  · funext j
    simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    exact hcoef j
  · rw [sum_single] at h3
    rw [← h3]
    simp only [Units.val_mk0]
    first | (field_simp; ring) | field_simp

lemma Φ_smul {F : Type*} [Field F] {d : ℕ} (a : Fin d → F) (b : F) (c : Fˣ) :
    Φ ((c : F) • a, (c : F) * b) = Φ (a, b) := by
  funext x
  simp only [Φ, Pi.smul_apply, smul_eq_mul]
  have h : (∑ j, (c : F) * a j * x j = c * b) ↔ (∑ j, a j * x j = b) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_right_inj' c.ne_zero
  simp only [h]

noncomputable def S (F : Type*) [Field F] [Fintype F] (d : ℕ) : Finset ((Fin d → F) × F) :=
  Finset.univ.filter fun p => p.1 ≠ 0

noncomputable def N (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ := ((S F d).image Φ).card

lemma card_S (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (S F d).card = (Fintype.card F ^ d - 1) * Fintype.card F := by
  have h : S F d = (Finset.univ.erase (0 : Fin d → F)) ×ˢ (Finset.univ : Finset F) := by
    ext p
    simp [S]
  rw [h, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

lemma encard_eq (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (hypClass F d).encard = (N F d : ℕ∞) := by
  have h : hypClass F d = (((S F d).image Φ : Finset ((Fin d → F) → ℝ)) : Set ((Fin d → F) → ℝ)) := by
    ext g
    simp only [hypClass, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, S,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, b, rfl⟩
      exact ⟨(a, b), ha, rfl⟩
    · rintro ⟨⟨a, b⟩, ha, rfl⟩
      exact ⟨a, ha, b, rfl⟩
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  rfl

lemma fiber_card {F : Type*} [Field F] [Fintype F] {d : ℕ} (p0 : (Fin d → F) × F)
    (hp0 : p0 ∈ S F d) :
    ((S F d).filter fun p => Φ p = Φ p0).card = Fintype.card F - 1 := by
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
  rw [← Fintype.card_units, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (c : Fˣ) _ => ((c : F) • p0.1, (c : F) * p0.2))
  · intro c _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Φ_smul p0.1 p0.2 c⟩
    intro h0
    exact hp0 ((smul_eq_zero.mp h0).resolve_left c.ne_zero)
  · intro c1 _ c2 _ h
    obtain ⟨i, hi⟩ : ∃ i, p0.1 i ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hp0 (funext hc)
    have h1 := congrFun (congrArg Prod.fst h) i
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    exact Units.ext (mul_right_cancel₀ hi h1)
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨c, h1, h2⟩ := Φ_eq_imp (a := p0.1) (b := p0.2) (a' := p.1) (b' := p.2) hp0 hp.1 hp.2.symm
    exact ⟨c, Finset.mem_univ _, Prod.ext h1.symm h2.symm⟩

lemma N_mul (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    N F d * (Fintype.card F - 1) = Fintype.card F * (Fintype.card F ^ d - 1) := by
  rw [mul_comm (Fintype.card F), ← card_S F d, Finset.card_eq_sum_card_image Φ (S F d)]
  symm
  apply Finset.sum_const_nat
  intro g hg
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hg
  exact fiber_card p0 hp0

lemma geom (q d : ℕ) (hq : 1 ≤ q) :
    (∑ j ∈ Finset.range d, q ^ j) * (q - 1) = q ^ d - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : 1 ≤ (k + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    simp only [Nat.add_sub_cancel]
    have e : (k + 1) ^ d * (k + 1) = (k + 1) ^ d * k + (k + 1) ^ d := by ring
    rw [e]
    generalize (k + 1) ^ d * k = M
    generalize (k + 1) ^ d = P at hp ⊢
    omega

end DHAux

open DynHaussler

theorem solution (F : Type*) [Field F] [Fintype F] (d : ℕ) (hd : 1 ≤ d) :
    ∃ N : ℕ, (hypClass F d).encard = N ∧
      N * (Fintype.card F - 1) = Fintype.card F * (Fintype.card F ^ d - 1) ∧
      N = Fintype.card F * ∑ j ∈ Finset.range d, Fintype.card F ^ j ∧
      Fintype.card F ^ d ≤ N := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h1 := DHAux.N_mul F d
  have hg := DHAux.geom (Fintype.card F) d (by omega)
  have h2 : DHAux.N F d = Fintype.card F * ∑ j ∈ Finset.range d, Fintype.card F ^ j := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card F - 1 by omega)
    rw [h1, mul_assoc, hg]
  refine ⟨DHAux.N F d, DHAux.encard_eq F d, h1, h2, ?_⟩
  rw [h2]
  have h3 : Fintype.card F ^ (d - 1) ≤ ∑ j ∈ Finset.range d, Fintype.card F ^ j :=
    Finset.single_le_sum (f := fun j => Fintype.card F ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  calc Fintype.card F ^ d = Fintype.card F * Fintype.card F ^ (d - 1) := by
        rw [← pow_succ']
        congr 1
        omega
    _ ≤ _ := Nat.mul_le_mul_left _ h3
