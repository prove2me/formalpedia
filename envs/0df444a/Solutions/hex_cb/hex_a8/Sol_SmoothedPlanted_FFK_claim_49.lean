-- Prove2me | solution 1 for SmoothedPlanted.FFK.claim_49
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T21:20:15.444231+00:00
-- url     : https://prove2.me/submissions/aa4f39d0-087f-4a8e-b9bf-5702cdecc8e0

import Definitions.hex_a1.hex_65.Def_SmoothedPlanted_FFK_Reweighted
import Definitions.hex_0c.hex_03.Def_SmoothedPlanted_FFK_Certifiable

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

open SmoothedPlanted.FFK Matrix
open scoped Matrix.Norms.L2Operator

lemma quad_le_norm {q : ℕ} (P : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ ‖P‖ * (x ⬝ᵥ x) := by
  set X : EuclideanSpace ℝ (Fin q) := (EuclideanSpace.equiv (Fin q) ℝ).symm x
  have h2 := Matrix.l2_opNorm_mulVec P X
  have h1 := real_inner_le_norm X ((EuclideanSpace.equiv (Fin q) ℝ).symm (P *ᵥ X.ofLp))
  have e1 : inner ℝ X ((EuclideanSpace.equiv (Fin q) ℝ).symm (P *ᵥ X.ofLp)) = x ⬝ᵥ (P *ᵥ x) := by
    simp [X, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have e2 : ‖X‖ * ‖X‖ = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_mul_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [X]
  have hn : 0 ≤ ‖X‖ := norm_nonneg _
  calc x ⬝ᵥ (P *ᵥ x) ≤ ‖X‖ * ‖(EuclideanSpace.equiv (Fin q) ℝ).symm (P *ᵥ X.ofLp)‖ := e1 ▸ h1
    _ ≤ ‖X‖ * (‖P‖ * ‖X‖) := mul_le_mul_of_nonneg_left h2 hn
    _ = ‖P‖ * (x ⬝ᵥ x) := by rw [← e2]; ring

theorem solution {m q : ℕ} (Pi : Matrix (Fin q) (Fin q) ℝ) (δ : ℝ)
    (hPi : (Pi - Matrix.of (fun _ _ => δ)).PosSemidef) :
    ((biasedMatrix Pi : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ) -
      Matrix.of (fun _ _ => δ) + spectralNorm Pi • 1).PosSemidef := by
  classical
  have hsymP : ∀ a b, Pi b a = Pi a b := by
    intro a b
    have := hPi.1.apply a b
    simp at this; linarith
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext (fun u v => ?_)
    simp only [biasedMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, star_trivial]
    by_cases h : v.1 = u.1
    · simp [h, eq_comm]
    · have h' : u.1 ≠ v.1 := fun e => h e.symm
      simp [h, h', hsymP, eq_comm]
  · set s : Fin q → ℝ := fun a => ∑ i, x (i, a)
    have hA := hPi.dotProduct_mulVec_nonneg s
    have hB : ∀ i : Fin m, (fun a => x (i, a)) ⬝ᵥ (Pi *ᵥ fun a => x (i, a)) ≤
        spectralNorm Pi * ((fun a => x (i, a)) ⬝ᵥ fun a => x (i, a)) := fun i => quad_le_norm Pi _
    have key : star x ⬝ᵥ (((biasedMatrix Pi : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ) -
        Matrix.of (fun _ _ => δ) + spectralNorm Pi • 1) *ᵥ x) =
        star s ⬝ᵥ ((Pi - Matrix.of (fun _ _ => δ)) *ᵥ s) +
        ∑ i : Fin m, (spectralNorm Pi * ((fun a => x (i, a)) ⬝ᵥ fun a => x (i, a)) -
          (fun a => x (i, a)) ⬝ᵥ (Pi *ᵥ fun a => x (i, a))) := by
      have inner : ∀ i a, ∑ j : Fin m, ∑ b : Fin q,
          ((if i = j then 0 else Pi a b) - δ + spectralNorm Pi * (if (i, a) = (j, b) then 1 else 0)) * x (j, b)
          = (∑ j : Fin m, ∑ b : Fin q, (Pi a b - δ) * x (j, b)) - (∑ b, Pi a b * x (i, b))
            + spectralNorm Pi * x (i, a) := by
        intro i a
        have : ∀ j b, ((if i = j then 0 else Pi a b) - δ + spectralNorm Pi * (if (i, a) = (j, b) then 1 else 0)) * x (j, b)
            = (Pi a b - δ) * x (j, b) - (if i = j then Pi a b * x (j, b) else 0)
              + (if i = j then (if a = b then spectralNorm Pi * x (j, b) else 0) else 0) := by
          intro j b
          by_cases h1 : i = j <;> by_cases h2 : a = b <;> simp [h1, h2] <;> (try ring)
        simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [Finset.sum_ite_eq]
      have lhs : star x ⬝ᵥ (((biasedMatrix Pi : Matrix (Fin m × Fin q) (Fin m × Fin q) ℝ) -
          Matrix.of (fun _ _ => δ) + spectralNorm Pi • 1) *ᵥ x) =
          ∑ i : Fin m, ∑ a : Fin q, x (i, a) * ((∑ j : Fin m, ∑ b : Fin q, (Pi a b - δ) * x (j, b))
            - (∑ b, Pi a b * x (i, b)) + spectralNorm Pi * x (i, a)) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => ?_))
        rw [← inner i a]
        congr 1
      rw [lhs]
      have r1 : star s ⬝ᵥ ((Pi - Matrix.of (fun _ _ => δ)) *ᵥ s) =
          ∑ i : Fin m, ∑ a : Fin q, x (i, a) * (∑ j : Fin m, ∑ b : Fin q, (Pi a b - δ) * x (j, b)) := by
        have hT : ∀ a, ∑ b, (Pi a b - δ) * s b = ∑ j : Fin m, ∑ b : Fin q, (Pi a b - δ) * x (j, b) := by
          intro a
          simp only [s, Finset.mul_sum]
          exact Finset.sum_comm
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply]
        simp_rw [hT]
        simp only [s, Finset.sum_mul]
        exact Finset.sum_comm
      rw [r1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [dotProduct, Matrix.mulVec]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [key]
    have : 0 ≤ ∑ i : Fin m, (spectralNorm Pi * ((fun a => x (i, a)) ⬝ᵥ fun a => x (i, a)) -
          (fun a => x (i, a)) ⬝ᵥ (Pi *ᵥ fun a => x (i, a))) :=
      Finset.sum_nonneg (fun i _ => by linarith [hB i])
    linarith
