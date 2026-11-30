-- Prove2me | solution 1 for CliffordCert.Optimal.finite_field_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:45.644726+00:00
-- url     : https://prove2.me/submissions/52d67a59-3638-4161-a752-fdedb3dcf2e4

import Definitions.hex_0b.hex_91.Def_CliffordCert_Optimal_symplectic
set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal
namespace CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
lemma gc_spreadLine_some (a : ℕ) (c : SpreadField a) :
    spreadLine a (some c) =
      LinearMap.range ((LinearMap.id : SpreadField a →ₗ[F₂] SpreadField a).prod
        (LinearMap.mulLeft F₂ c)) := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.prod_apply, LinearMap.id_coe, id_eq,
    LinearMap.mulLeft_apply]
  constructor
  · intro h; exact ⟨z.1, Prod.ext rfl (h.symm)⟩
  · rintro ⟨x, rfl⟩; rfl
lemma gc_spreadLine_none (a : ℕ) :
    spreadLine a none = LinearMap.range (LinearMap.inr F₂ (SpreadField a) (SpreadField a)) := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.inr_apply]
  constructor
  · intro h; exact ⟨z.2, Prod.ext h.symm rfl⟩
  · rintro ⟨x, rfl⟩; rfl
theorem gc_finite_field_spread (a : ℕ) (ha : 1 ≤ a) :
    Nat.card (SpreadField a) = 2^a ∧
    Module.finrank F₂ (SpreadField a) = a ∧
    Nat.card (Option (SpreadField a)) = 2^a+1 ∧
    (∀ z : SpreadField a × SpreadField a, ∃ b, z ∈ spreadLine a b) ∧
    (∀ b, Module.finrank F₂ (spreadLine a b) = a) ∧
    (∀ b c, b ≠ c → spreadLine a b ⊓ spreadLine a c = ⊥) := by
  have ha0 : a ≠ 0 := by omega
  have hcard : Nat.card (SpreadField a) = 2 ^ a := GaloisField.card 2 a ha0
  have hfin : Module.finrank F₂ (SpreadField a) = a := GaloisField.finrank 2 ha0
  refine ⟨hcard, hfin, ?_, ?_, ?_, ?_⟩
  · haveI : Finite (SpreadField a) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    letI := Fintype.ofFinite (SpreadField a)
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hcard]
  · intro z
    by_cases hx : z.1 = 0
    · exact ⟨none, hx⟩
    · refine ⟨some (z.2 / z.1), ?_⟩
      show z.2 = z.2 / z.1 * z.1
      field_simp
  · intro b
    cases b with
    | none =>
      rw [gc_spreadLine_none, LinearMap.finrank_range_of_inj LinearMap.inr_injective, hfin]
    | some c =>
      rw [gc_spreadLine_some, LinearMap.finrank_range_of_inj, hfin]
      intro x y h
      have := congrArg Prod.fst h
      simpa using this
  · intro b c hbc
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ ⟨h1, h2⟩
    rw [Submodule.mem_bot]
    cases b with
    | none =>
      cases c with
      | none => exact absurd rfl hbc
      | some c =>
        change x = 0 at h1
        change y = c * x at h2
        subst h1; simp_all
    | some b =>
      cases c with
      | none =>
        change x = 0 at h2
        change y = b * x at h1
        subst h2; simp_all
      | some c =>
        change y = b * x at h1
        change y = c * x at h2
        have hbc' : b ≠ c := fun h => hbc (by rw [h])
        have : (b - c) * x = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hbc'
        · subst h; simp_all
end CliffordCert.Optimal
open CliffordCert.Optimal in
theorem solution (a : ℕ) (ha : 1 ≤ a) :
    Nat.card (SpreadField a) = 2^a ∧
    Module.finrank F₂ (SpreadField a) = a ∧
    Nat.card (Option (SpreadField a)) = 2^a+1 ∧
    (∀ z : SpreadField a × SpreadField a, ∃ b, z ∈ spreadLine a b) ∧
    (∀ b, Module.finrank F₂ (spreadLine a b) = a) ∧
    (∀ b c, b ≠ c → spreadLine a b ⊓ spreadLine a c = ⊥) :=
  gc_finite_field_spread a ha
