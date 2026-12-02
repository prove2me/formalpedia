-- Prove2me | solution 1 for GMRDiversity.lemma_2_steps_iv_v
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:03:47.825715+00:00
-- url     : https://prove2.me/submissions/b821841c-ff18-4a4d-a38e-da3aa20abdc1

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic

section
namespace GMRDiversity.Dev.Alg
open ExtremalForrelation.Nonadaptive

theorem dot_add_left {n : ℕ} (x y z : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {n : ℕ} (x y z : V n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_smul_left {n : ℕ} (c : ZMod 2) (x y : V n) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_nondeg {n : ℕ} (d : V n) (h : ∀ v : V n, dot v d = 0) : d = 0 := by
  funext k
  have := h (Pi.single k 1)
  simp only [dot, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  simpa using this

/-- `dot · y` as a linear functional. -/
def dotL {n : ℕ} (y : V n) : V n →ₗ[ZMod 2] ZMod 2 where
  toFun v := dot v y
  map_add' a b := dot_add_left a b y
  map_smul' c a := by simpa using dot_smul_left c a y

theorem card_ker_half {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    (f : M →ₗ[ZMod 2] ZMod 2) (hf : ∃ m, f m ≠ 0) :
    2 * Nat.card (LinearMap.ker f) = Nat.card M := by
  have hsurj : Function.Surjective f := by
    obtain ⟨m, hm⟩ := hf
    intro c
    have h1 : f m = 1 := by
      revert hm; generalize f m = t; revert t; decide
    refine ⟨c • m, ?_⟩
    simp [h1]
  have e := (f.quotKerEquivOfSurjective hsurj).toEquiv
  have h2 : Nat.card (M ⧸ LinearMap.ker f) = 2 := by
    rw [Nat.card_congr e]; simp
  have := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  rw [h2] at this
  omega

end GMRDiversity.Dev.Alg
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Alg

theorem chk_lemma_2_steps_iv_v {n : ℕ} (x xhat : V n) :
    (xhat = x → ∀ v : V n, dot v xhat = dot v x) ∧
    (xhat ≠ x → 2 * Nat.card {v : V n // dot v xhat = dot v x} = 2 ^ n) ∧
    (∀ ρ f : ℝ, 0 < ρ → f = ρ + (1 - ρ) / 2 * f → f = 2 * ρ / (1 + ρ)) ∧
    (∀ η : ℝ, 0 < η → 2 * (η / 8) / (1 + η / 8) ≤ η / 4) := by
  refine ⟨fun h v => by rw [h], ?_, ?_, ?_⟩
  · intro hne
    have hd : xhat + x ≠ 0 := by
      intro h
      apply hne
      funext k
      have := congrFun h k
      simp only [Pi.add_apply, Pi.zero_apply] at this
      revert this; generalize xhat k = a; generalize x k = b; revert a b; decide
    have hf : ∃ m, (dotL (xhat + x)) m ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hd (dot_nondeg _ hc)
    have key := card_ker_half (dotL (xhat + x)) hf
    have e : {v : V n // dot v xhat = dot v x} ≃ LinearMap.ker (dotL (xhat + x)) :=
      Equiv.subtypeEquivRight (fun v => by
        simp only [LinearMap.mem_ker, dotL, LinearMap.coe_mk, AddHom.coe_mk, dot_add_right]
        revert v
        intro v
        generalize dot v xhat = a; generalize dot v x = b; revert a b; decide)
    rw [Nat.card_congr e, key]
    simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  · intro ρ f hρ h
    have h1 : (0:ℝ) < 1 + ρ := by linarith
    field_simp
    nlinarith [h]
  · intro η hη
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2_steps_iv_v := @GMRDiversity.chk_lemma_2_steps_iv_v
