-- Prove2me | solution 1 for SmallBiasPRF.Supplement.theorem_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:32:31.806321+00:00
-- url     : https://prove2.me/submissions/c54a5b25-1d7b-4726-a010-8c0ea8a593f7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_87.hex_4f.Def_SmallBiasPRF_IsPerfectERF
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_56.hex_21.Def_SmallBiasPRF_HasMinRelDist
import Definitions.hex_93.hex_f5.Def_SmallBiasPRF_basicF
import Theorems.hex_d8.hex_0d.Thm_SmallBiasPRF_lemma_10
import Theorems.hex_d6.hex_68.Thm_SmallBiasPRF_Supplement_theorem_6

set_option autoImplicit false

namespace SB7
open SmallBiasPRF

open Classical in
lemma map_toReal {K K' : Type*} [Fintype K] (p : PMF K) (f : K → K') (b : K') :
    ((p.map f) b).toReal = ∑ a, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl
  · intro a _
    split_ifs
    · exact PMF.apply_ne_top p a
    · simp

lemma pmfExp_map {K K' : Type*} [Fintype K] [Fintype K'] (p : PMF K) (f : K → K')
    (g : K' → ℝ) : pmfExp (p.map f) g = pmfExp p fun a => g (f a) := by
  classical
  unfold pmfExp
  simp only [map_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pmfExp_bind {K K' : Type*} [Fintype K] [Fintype K'] (p : PMF K) (q : K → PMF K')
    (g : K' → ℝ) : pmfExp (p.bind q) g = pmfExp p fun a => pmfExp (q a) g := by
  unfold pmfExp
  have h : ∀ b, ((p.bind q) b).toReal = ∑ a, (p a).toReal * ((q a) b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ENNReal.toReal_mul]
    · intro a _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (q a) b)
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma pmfExp_uniform {K : Type*} [Fintype K] [Nonempty K] (g : K → ℝ) :
    pmfExp (PMF.uniformOfFintype K) g = uavg g := by
  unfold pmfExp uavg
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

lemma uavg_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → ℝ) :
    uavg P = uavg fun a => uavg fun b => P (a, b) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

/-- Expectation under the key law with a pushed-forward uniform selector. -/
lemma key {KE : Type*} [Fintype KE] [Nonempty KE] {m₁ m₂ : ℕ} (sel : KE → Fin m₂ → Fin m₁)
    (g : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) → ℝ) :
    pmfExp (selKeyLaw ((PMF.uniformOfFintype KE).map sel)) g =
      uavg fun κ : KE × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) => g (sel κ.1, κ.2) := by
  unfold selKeyLaw
  rw [pmfExp_bind, pmfExp_map, pmfExp_uniform, uavg_prod]
  refine congrArg uavg (funext fun ke => ?_)
  rw [pmfExp_map, pmfExp_uniform]

end SB7

namespace SB4
open SmallBiasPRF

/-- Expectation under the key law of a uniform selector is the uniform average. -/
lemma key {m₁ m₂ : ℕ} [NeZero m₁]
    (g : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) → ℝ) :
    pmfExp (selKeyLaw (PMF.uniformOfFintype (Fin m₂ → Fin m₁))) g = uavg g := by
  unfold selKeyLaw
  rw [SB7.pmfExp_bind, SB7.pmfExp_uniform, SB7.uavg_prod g]
  refine congrArg uavg (funext fun π => ?_)
  rw [SB7.pmfExp_map, SB7.pmfExp_uniform]

end SB4

open SmallBiasPRF in
theorem solution (n m₁ m₂ k : ℕ) [NeZero n] [NeZero m₁]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2)) (hH : HasMinRelDist H (7 / 16))
    (R : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (hR : IsPerfectERF R k)
    (hm₂ : 4096 * (n + m₁) + k - 1 ≤ m₂) :
    GeneratesBiasedSpace
      (PMF.uniformOfFintype ((Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3)))
      (fun κ : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) =>
        basicF H R κ.1 κ.2.1 κ.2.2)
      ((2 : ℝ) ^ (-(2 * (n : ℤ)))) := by
  classical
  have hsingle : ∀ A : Finset (Fin n → ZMod 2), A.Nonempty →
      ∀ Sfam : (Fin n → ZMod 2) → Finset (Fin m₂), (∀ a ∈ A, 4096 * (n + m₁) ≤ (Sfam a).card) →
        |pmfExp (selKeyLaw (PMF.uniformOfFintype (Fin m₂ → Fin m₁)))
            (fun κ => paritySign (∑ a ∈ A, basicFS H (Sfam a) κ.1 κ.2.1 κ.2.2 a))| ≤
          (2 : ℝ) ^ (-(2 * (n : ℤ))) := by
    intro A hA Sfam hS
    have h6 := SmallBiasPRF.Supplement.theorem_6 n m₁ m₂ A hA Sfam hS H hH
    rw [SB4.key]
    exact h6.1.trans h6.2
  have h10 := lemma_10 n m₁ m₂ k H R (PMF.uniformOfFintype (Fin m₂ → Fin m₁)) _
    (by positivity) hsingle hR hm₂
  intro A hA T hT
  have h := h10 A hA T hT
  rw [SB4.key] at h
  rw [SB7.pmfExp_uniform]
  exact h
