-- Prove2me | Theorems.hex_25.hex_78.Thm_NullConeGravity_finite_window_hilbert_schmidt_approximation
-- name    : NullConeGravity.finite_window_hilbert_schmidt_approximation
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:58:13.535183+00:00
-- url     : https://prove2.me/theorems/25783aa7-42e1-46b8-93ad-9466b062cc22
-- title:
--   Finite-window Hilbert–Schmidt approximation in Appendix E.3
-- statement:
--   Suppose the mixed overlaps of a state with an orthonormal product family exhaust its independently reflected norm. Exact rectangular cuts then converge in norm. Entrywise convergence of another family gives the stated finite sum of squared errors and norm convergence on every fixed rectangle. Choosing a large rectangle and then approximating its entries recovers the state in norm.
-- source:
--   https://arxiv.org/html/2611.34924v1#A5.E18

import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter
open scoped Topology

theorem NullConeGravity.finite_window_hilbert_schmidt_approximation {ι κ H D : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (f : Filter D) (q : κ × ι → H) (hq : Orthonormal ℂ q)
    (x : H) (N : κ × ι → ℂ) (M : D → κ × ι → ℂ)
    (mixed : ∀ p, inner ℂ (q p) x = N p)
    (reflectedNorm : ‖x‖ ^ 2 = ∑' p, ‖N p‖ ^ 2)
    (entry : ∀ p, Tendsto (fun a => M a p) f (𝓝 (N p))) :
    let cut := fun (S : Finset κ) (T : Finset ι) (w : κ × ι → ℂ) =>
      ∑ p ∈ S.product T, w p • q p
    Tendsto (fun u : Finset κ × Finset ι => cut u.1 u.2 N) atTop (𝓝 x) ∧
      (∀ (S : Finset κ) (T : Finset ι) (a : D),
        ‖cut S T (M a) - cut S T N‖ ^ 2 =
          ∑ p ∈ S.product T, ‖M a p - N p‖ ^ 2) ∧
      (∀ (S : Finset κ) (T : Finset ι),
        Tendsto (fun a => ‖cut S T (M a) - cut S T N‖ ^ 2) f (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (S : Finset κ) (T : Finset ι),
        ∀ᶠ a in f, ‖cut S T (M a) - x‖ < ε) := by
  sorry
