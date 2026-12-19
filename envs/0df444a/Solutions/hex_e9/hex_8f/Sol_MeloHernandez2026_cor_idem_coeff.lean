-- Prove2me | solution 1 for MeloHernandez2026.cor_idem_coeff
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:33:59.349939+00:00
-- url     : https://prove2.me/submissions/09ce1024-368f-48de-aed5-c1476b7476f8

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

open MonoidAlgebra MeloHernandez2026

theorem mh_p3_key {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) :
    x.coeff 1 = (∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹)
      + x.coeff 1 * x.coeff 1 := by
  have key : (x * x).coeff 1 = ∑ g, x.coeff g * x.coeff g⁻¹ := by
    rw [MonoidAlgebra.coeff_mul_antidiag x x 1 (Finset.univ.image fun g => (g, g⁻¹))]
    · rw [Finset.sum_image]
      intro a _ b _ h
      simpa using congrArg Prod.fst h
    · intro p
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, rfl⟩; simp
      · intro h
        exact ⟨p.1, by ext <;> simp [eq_inv_of_mul_eq_one_right h]⟩
  rw [hx] at key
  have split : ∑ g, x.coeff g * x.coeff g⁻¹ =
      ∑ g, (if (g ∈ H ∧ g ≠ 1) then x.coeff g * x.coeff g⁻¹ else 0) +
      ∑ g, (if g = 1 then x.coeff g * x.coeff g⁻¹ else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h1 : g = 1
    · subst h1; simp
    · by_cases hH : g ∈ H
      · simp [h1, hH]
      · simp [h1, hH, hsupp g hH]
  rw [split, Finset.sum_ite_eq', ← Finset.sum_filter] at key
  simp only [Finset.mem_univ, if_true, inv_one] at key
  exact key

theorem solution {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x)
    (he : x.coeff 1 * x.coeff 1 = x.coeff 1) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ = 0 := by
  have := mh_p3_key H x hsupp hx
  linear_combination -this - he
