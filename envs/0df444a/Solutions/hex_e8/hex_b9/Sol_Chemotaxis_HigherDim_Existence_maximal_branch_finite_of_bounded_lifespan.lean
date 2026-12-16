-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.maximal_branch_finite_of_bounded_lifespan
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:06:46.681195+00:00
-- url     : https://prove2.me/submissions/6199d4ee-e4f9-420d-ae53-f1880bc1f812

import Definitions.hex_a9.hex_c1.Def_Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- A uniform upper bound removes the upper-blowup side of the alternative. -/
theorem smallNear_of_bounded_alternative
    {T M : ℝ} (hT : 0 < T) {u : ℝ → Scalar n}
    (halt : EndpointAlternative Ω T u)
    (hbound : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M) :
    ArbitrarilySmallNear Ω T u := by
  change UnboundedNear Ω T u ∨ ArbitrarilySmallNear Ω T u at halt
  rcases halt with hunb | hsmall
  · exfalso
    obtain ⟨t, ht, x, hx, hlt⟩ := hunb M 0 ⟨le_rfl, hT⟩
    exact (not_le_of_gt hlt) (hbound t ⟨ht.1.le, ht.2⟩ x hx)
  · exact hsmall
end
end Chemotaxis.HigherDim.Existence
end

open Set Filter Topology
open scoped ContDiff
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem solution
    (P : Parameters) (u₀ : Scalar n) {τ M : ℝ}
    (hlife : ∀ (T : ℝ) (u v : ℝ → Scalar n),
      IsSolution Ω φ P T u₀ u v →
        T ≤ τ ∧ ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ M)
    (branch : MaximalSolution Ω φ P u₀) :
    ∃ (Tmax : ℝ) (u v : ℝ → Scalar n) (hT : 0 < Tmax)
      (hsol : IsSolution Ω φ P Tmax u₀ u v)
      (halt : EndpointAlternative Ω Tmax u),
      branch = .finite Tmax u v hT hsol halt ∧
        Tmax ≤ τ ∧
        (∀ t ∈ Ico 0 Tmax, ∀ x ∈ closure Ω, u t x ≤ M) ∧
        ArbitrarilySmallNear Ω Tmax u := by
  cases branch with
  | finite Tmax u v hT hsol halt =>
    obtain ⟨hcap, hbound⟩ := hlife Tmax u v hsol
    exact ⟨Tmax, u, v, hT, hsol, halt, rfl, hcap, hbound,
      smallNear_of_bounded_alternative hT halt hbound⟩
  | global u v hsol =>
    exfalso
    have hS : 0 < |τ| + 1 := by linarith only [abs_nonneg τ]
    have hcap := (hlife (|τ| + 1) u v (hsol (|τ| + 1) hS)).1
    linarith only [hcap, le_abs_self τ]
