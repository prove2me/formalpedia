-- Prove2me | Theorems.hex_28.hex_1a.Thm_NullConeGravity_finite_open_chain_amplitudes
-- name    : NullConeGravity.finite_open_chain_amplitudes
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T04:00:04.976136+00:00
-- url     : https://prove2.me/theorems/281a6dc5-c75f-5135-bb78-4a5e19111aca
-- title:
--   Null cone Eq. (4.31) — Error and convergence for several open cuts
-- statement:
--   For a fixed incoming and outgoing vector and a finite chain of unitary steps, insert a contractive cutoff at every internal cut. The amplitude error is bounded by the outgoing norm times the sum of the omitted components of the exact evolved incoming state. If the cutoffs recover each of those finitely many exact states, the regulated amplitude converges. The same filter may represent independently varied cutoffs.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (4.31). https://arxiv.org/html/2611.34924v1#S4.E31

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.Continuity

open Filter
open scoped Topology InnerProductSpace

theorem NullConeGravity.finite_open_chain_amplitudes {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : Filter α}
    (U : ℕ → E ≃ₗᵢ[ℂ] E) (P : α → ℕ → E →L[ℂ] E)
    (hP : ∀ a j z, ‖P a j z‖ ≤ ‖z‖) (last : E ≃ₗᵢ[ℂ] E) (φ ψ : E) (n : ℕ)
    (restore : ∀ j < n, Tendsto
       (fun a => P a j (Nat.rec ψ (fun k x => U k x) (j+1))) F
       (𝓝 (Nat.rec ψ (fun k x => U k x) (j+1)))) :
    let fullState := fun j => Nat.rec ψ (fun k x => U k x) j
    let cutState := fun a j => Nat.rec ψ (fun k x => P a k (U k x)) j
    let exactAmplitude := ⟪φ, last (fullState n)⟫_ℂ
    let cutAmplitude := fun a => ⟪φ, last (cutState a n)⟫_ℂ
    (∀ a, ‖exactAmplitude - cutAmplitude a‖ ≤
      ‖φ‖ * ∑ j ∈ Finset.range n, ‖fullState (j+1) - P a j (fullState (j+1))‖) ∧
    Tendsto cutAmplitude F (𝓝 exactAmplitude) := by sorry
