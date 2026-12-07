-- Prove2me | solution 1 for SmallBiasPRF.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:29:33.63248+00:00
-- url     : https://prove2.me/submissions/5d09b8af-b754-4b55-9569-986ab1e1238e

import Mathlib
import Definitions.hex_87.hex_4f.Def_SmallBiasPRF_IsPerfectERF
import Definitions.hex_23.hex_79.Def_SmallBiasPRF_GeneratesBiasedSpace
import Definitions.hex_93.hex_f5.Def_SmallBiasPRF_basicF
import Theorems.hex_93.hex_7d.Thm_SmallBiasPRF_lemma_3

set_option autoImplicit false

namespace SB10

/-- inner product over `𝔽₂` -/
def ip {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i * y i

/-- adjointness of the transpose -/
lemma ip_transpose {c₁ c₂ : ℕ} (R : (Fin c₁ → ZMod 2) →ₗ[ZMod 2] (Fin c₂ → ZMod 2))
    (a : Fin c₂ → ZMod 2) (x : Fin c₁ → ZMod 2) :
    ip a (R x) = ip (Matrix.toLin' (LinearMap.toMatrix' R).transpose a) x := by
  have hR : R x = (LinearMap.toMatrix' R).mulVec x := by
    rw [LinearMap.toMatrix'_mulVec]
  unfold ip
  rw [hR]
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- indicator vector of a mask -/
def ind {n : ℕ} (T : Finset (Fin n)) : Fin n → ZMod 2 := fun j => if j ∈ T then 1 else 0

lemma ind_ne {n : ℕ} (T : Finset (Fin n)) (hT : T.Nonempty) : ind T ≠ 0 := by
  obtain ⟨j, hj⟩ := hT
  intro h
  have h1 := congrFun h j
  unfold ind at h1
  rw [if_pos hj] at h1
  exact one_ne_zero h1

lemma sum_T {n : ℕ} (T : Finset (Fin n)) (y : Fin n → ZMod 2) : ∑ j ∈ T, y j = ip (ind T) y := by
  unfold ip ind
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

lemma sum_supp {m : ℕ} (r y : Fin m → ZMod 2) :
    ip r y = ∑ i ∈ Finset.univ.filter (fun i => r i ≠ 0), y i := by
  have key : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  unfold ip
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : r i = 0
  · rw [if_neg (not_not.mpr h), h, zero_mul]
  · rw [if_pos h, key _ h, one_mul]

end SB10

open SmallBiasPRF in
theorem solution (n m₁ m₂ k : ℕ) [NeZero n] [NeZero m₁]
    (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m₁ → ZMod 2))
    (R : (Fin m₂ → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (ν : PMF (Fin m₂ → Fin m₁)) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hsingle : ∀ A : Finset (Fin n → ZMod 2), A.Nonempty →
      ∀ Sfam : (Fin n → ZMod 2) → Finset (Fin m₂), (∀ a ∈ A, 4096 * (n + m₁) ≤ (Sfam a).card) →
        |pmfExp (selKeyLaw ν)
            (fun κ => paritySign (∑ a ∈ A, basicFS H (Sfam a) κ.1 κ.2.1 κ.2.2 a))| ≤ ε)
    (hR : IsPerfectERF R k) (hm₂ : 4096 * (n + m₁) + k - 1 ≤ m₂) :
    GeneratesBiasedSpace (selKeyLaw ν) (fun κ a => basicF H R κ.1 κ.2.1 κ.2.2 a) ε := by
  classical
  intro A hA T hT
  have hk1 : 1 ≤ k := hR.1
  have hkm : k ≤ m₂ := hR.2.1
  have hdist := (lemma_3 R k hk1 hkm).mp hR
  let r : (Fin n → ZMod 2) → (Fin m₂ → ZMod 2) := fun a =>
    Matrix.toLin' (LinearMap.toMatrix' R).transpose (SB10.ind (T a))
  let Sfam : (Fin n → ZMod 2) → Finset (Fin m₂) := fun a =>
    Finset.univ.filter (fun i => r a i ≠ 0)
  have hS : ∀ a ∈ A, 4096 * (n + m₁) ≤ (Sfam a).card := by
    intro a ha
    have h := hdist (SB10.ind (T a)) (SB10.ind_ne (T a) (hT a ha))
    have h2 : (Sfam a).card = hammingNorm (r a) := by
      unfold hammingNorm
      rfl
    have h3 : hammingNorm (r a) =
        hammingNorm (Matrix.toLin' (LinearMap.toMatrix' R).transpose (SB10.ind (T a))) := rfl
    omega
  have h := hsingle A hA Sfam hS
  have e : (fun κ : (Fin m₂ → Fin m₁) × (Fin m₂ → ZMod 3) × (Fin m₂ → ZMod 3) =>
        paritySign (∑ a ∈ A, ∑ j ∈ T a, basicF H R κ.1 κ.2.1 κ.2.2 a j)) =
      fun κ => paritySign (∑ a ∈ A, basicFS H (Sfam a) κ.1 κ.2.1 κ.2.2 a) := by
    funext κ
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold basicF basicFS GS
    rw [SB10.sum_T, SB10.ip_transpose, SB10.sum_supp]
  show |pmfExp (selKeyLaw ν) (fun κ =>
    paritySign (∑ a ∈ A, ∑ j ∈ T a, basicF H R κ.1 κ.2.1 κ.2.2 a j))| ≤ ε
  rw [e]
  exact h
