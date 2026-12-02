-- Prove2me | Theorems.hex_05.hex_f2.Thm_DeGiorgi_weakProblem_exists
-- name    : DeGiorgi.weakProblem_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:03:43.405675+00:00
-- url     : https://prove2.me/theorems/05f26f28-7cea-5271-b30e-0163de9e4932
-- title:
--   De Giorgi: weak Problem exists
-- statement:
--   Existence of weak solutions via Lax-Milgram.
--   The bilinear form `bilinFormOfCoeff` is bounded and coercive on `H₀¹(Ω)`
--   (proved above), and the RHS is a bounded linear functional, so Lax-Milgram
--   gives existence and uniqueness.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L33-L668
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean#L33-L668

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

theorem DeGiorgi.weakProblem_exists
    {Ω : Set E}
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    (rhs : (E → ℝ) → ℝ)
    (hF_add : ∀ u v : E → ℝ, MemH01 u Ω → MemH01 v Ω →
      rhs (fun x => u x + v x) = rhs u + rhs v)
    (hF_smul : ∀ c : ℝ, ∀ u : E → ℝ, MemH01 u Ω →
      rhs (fun x => c * u x) = c * rhs u)
    (hF_bounded : ∃ C, 0 ≤ C ∧ ∀ v : E → ℝ, MemH01 v Ω →
      ∀ hwv : MemW1pWitness 2 v Ω,
      |rhs v| ≤ C *
        (∫ x, ‖hwv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))) :
    ∃ u : E → ℝ, IsWeakSolution (d := d) ⟨Ω, hΩ, hΩ_bdd, A, rhs⟩ u := by sorry
