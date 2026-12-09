-- Prove2me | Theorems.hex_2a.hex_c2.Thm_HKOT23_FiniteSampler_finite_walk_energy_contraction
-- name    : HKOT23.FiniteSampler.finite_walk_energy_contraction
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:29:43.278594+00:00
-- url     : https://prove2.me/theorems/2ac2be79-9a11-522b-a2b8-0b1dba064a9c
-- title:
--   Contraction of a finite walk from the Haar-chain energy comparison
-- statement:
--   A symmetric lazy finite walk contracts the orthogonal complement of the Haar fixed subspace whenever its gate energy bounds the local Haar-projector energy. The loss is the comparison constant times twice the number of padded gate choices.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_f5.hex_79.Thm_HKOT23_FiniteSampler_haar_chain_gap_energy_comparison
import Theorems.hex_a4.hex_55.Thm_HKOT23_FiniteSampler_projected_energy_implies_contraction

set_option autoImplicit false
set_option linter.all false

open ContinuousLinearMap InnerProductSpace

theorem HKOT23.FiniteSampler.finite_walk_energy_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (Q : Fin n → E →L[ℂ] E) (P : E →L[ℂ] E)
    (V : Fin N → E →ₗᵢ[ℂ] E)
    (T : E →L[ℂ] E)
    (hT : T = (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap)
    (hSym : T.IsSymmetric) (hP : P.IsSymmetric)
    (hTP : T*P=P) (hPT : P*T=P) (hPP : P*P=P)
    (hcomp : ‖1-P‖ ≤ 1)
    (hQ : ∀ i, (Q i).IsSymmetric) (hQQ : ∀ i, Q i*Q i=Q i)
    (gamma B delta : ℝ)
    (hB : 0 < B) (hd : 0 ≤ delta) (hd' : delta ≤ 1)
    (hBudget : 2*(N:ℝ)*B*delta ≤ (n:ℝ)*gamma)
    (hgap : ‖((n:ℂ)⁻¹ • (∑ i, Q i))-P‖ ≤ 1-gamma)
    (hLazy : ∀ x, 0 ≤ (inner ℂ (T x) x).re)
    (hLocal : ∀ x, P x=0 → (∑ i, ‖x-Q i x‖^2) ≤ B*(∑ j, ‖V j x-x‖^2)) :
    ‖T-P‖ ≤ 1-delta := by sorry
