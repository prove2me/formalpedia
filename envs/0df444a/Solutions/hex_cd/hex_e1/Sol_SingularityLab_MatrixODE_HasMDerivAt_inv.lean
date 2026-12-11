-- Prove2me | solution 1 for SingularityLab.MatrixODE.HasMDerivAt.inv
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:22:16.379955+00:00
-- url     : https://prove2.me/submissions/66f62dc0-0189-42c9-aed5-9af2490e3a13

import Mathlib
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Theorems.hex_40.hex_71.Thm_SingularityLab_MatrixODE_HasMDerivAt_det


section




set_option linter.unusedSectionVars false

namespace SingularityLab.MatrixODE

open Matrix Finset Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]



namespace HasMDerivAt

variable {A B : ℝ → Matrix n n ℝ} {A' B' : Matrix n n ℝ} {t : ℝ}

private theorem unique {X : Matrix n n ℝ} (h1 : HasMDerivAt A A' t) (h2 : HasMDerivAt A X t) :
    A' = X := by
  ext i j
  exact (h1 i j).unique (h2 i j)

private theorem const (C : Matrix n n ℝ) (t : ℝ) : HasMDerivAt (fun _ => C) 0 t := fun i j => by
  simpa using hasDerivAt_const t (C i j)







private theorem mul (hA : HasMDerivAt A A' t) (hB : HasMDerivAt B B' t) :
    HasMDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := fun i j => by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => by
    convert (hA i k).fun_mul (hB k j) using 1







private theorem congr_of_eventuallyEq (hA : HasMDerivAt A A' t) (h : B =ᶠ[𝓝 t] A) :
    HasMDerivAt B A' t := fun i j =>
  (hA i j).congr_of_eventuallyEq (h.mono fun s hs => by show B s i j = A s i j; rw [hs])







/-- Entrywise derivative of `s ↦ (A s).updateRow j c` for a constant row `c`. -/
private theorem updateRow_const (hA : HasMDerivAt A A' t) (j : n) (c : n → ℝ) :
    HasMDerivAt (fun s => (A s).updateRow j c) (A'.updateRow j 0) t := fun i k => by
  by_cases hij : i = j
  · subst hij
    simpa using hasDerivAt_const t (c k)
  · simpa [Matrix.updateRow_ne hij] using hA i k

/-- Derivative of the inverse at a point where `det A ≠ 0`:
`(A⁻¹)' = −A⁻¹ A' A⁻¹`. -/
private theorem __p2m_sourceProof_03953f546add0d67 (hA : HasMDerivAt A A' t) (hdet : (A t).det ≠ 0) :
    HasMDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by
  -- entries of `A⁻¹` are differentiable at `t`
  have hdetd : HasDerivAt (fun s => (A s).det) ((A t).adjugate * A').trace t := hA.det
  have hentry : ∀ i j, DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) t := by
    intro i j
    have hadj : DifferentiableAt ℝ (fun s => (A s).adjugate i j) t := by
      simp only [Matrix.adjugate_apply]
      exact (hA.updateRow_const j (Pi.single i 1)).det.differentiableAt
    have : (fun s => (A s)⁻¹ i j) = fun s => ((A s).det)⁻¹ * (A s).adjugate i j := by
      funext s
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp [smul_eq_mul]
    rw [this]
    exact (hdetd.differentiableAt.inv hdet).mul hadj
  set X : Matrix n n ℝ := fun i j => deriv (fun s => (A s)⁻¹ i j) t
  have hX : HasMDerivAt (fun s => (A s)⁻¹) X t := fun i j => (hentry i j).hasDerivAt
  -- `A⁻¹ A = 1` near `t`
  have hev : (fun s => (A s)⁻¹ * A s) =ᶠ[𝓝 t] fun _ => (1 : Matrix n n ℝ) := by
    have hc : ContinuousAt (fun s => (A s).det) t := hdetd.continuousAt
    filter_upwards [hc.eventually_ne hdet] with s hs
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hs)
  have h1 := (hX.mul hA).unique ((const 1 t).congr_of_eventuallyEq hev)
  have hAA : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hXeq : X = -((A t)⁻¹ * A' * (A t)⁻¹) := by
    have h2 : X * A t * (A t)⁻¹ = -((A t)⁻¹ * A') * (A t)⁻¹ := by
      rw [eq_neg_of_add_eq_zero_left h1]
    rw [Matrix.mul_assoc, hAA, Matrix.mul_one] at h2
    rw [h2, Matrix.neg_mul]
  rw [← hXeq]
  exact hX

end HasMDerivAt

end SingularityLab.MatrixODE

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.MatrixODE.HasMDerivAt.__p2m_sourceProof_03953f546add0d67) := @SingularityLab.MatrixODE.HasMDerivAt.__p2m_sourceProof_03953f546add0d67
