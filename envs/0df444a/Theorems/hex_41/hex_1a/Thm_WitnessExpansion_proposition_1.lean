-- Prove2me | Theorems.hex_41.hex_1a.Thm_WitnessExpansion_proposition_1
-- name    : WitnessExpansion.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:49:57.70183+00:00
-- url     : https://prove2.me/theorems/411af688-ea44-5cd7-8031-13d1c7fd0736
-- title:
--   Proposition 1 — lower bound on free robustness from a WE violation
-- statement:
--   For $\alpha\in\mathbb N_+$, a positive semidefinite seed $\tilde W$ and a compact subgroup $G$ of free unitaries, if $C_{\tilde W,G,\alpha}>0$ then every state satisfies $R(\rho)\ge(\|\rho\|_{\tilde W,G,\alpha}-C_{\tilde W,G,\alpha})/(2C_{\tilde W,G,\alpha})$ (14), where $R(\rho)=\inf\{t\ge0\mid\exists\tau\in F,\ (\rho+t\tau)/(1+t)\in F\}$ (13).
--
--   Differences from the source:
--   - encoding: free set F ⊆ D(H), convex (standing assumption, p. 3) → hypotheses F ⊆ States D, F.Nonempty, Convex ℝ F; reason: a resource theory's free set is a nonempty convex set of states; nonemptiness only excludes the degenerate empty theory, where every sup is vacuous
--   - encoding: G a compact subgroup of U(D) → G : Subgroup (unitaryGroup D ℂ) with IsClosed G; reason: closed subgroups of the compact group U(D) are exactly its compact subgroups
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: R(ρ) ∈ [0, ∞], infimum of the feasible t → robustness F ρ : EReal with inf ∅ = ⊤; the bound cast to EReal; reason: a state with no feasible t has R = +∞ and the bound holds trivially, as in the source
-- source:
--   arXiv:2606.27105v1, Proposition 1, p. 5

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Proposition 1** (lower bound of free robustness from WE violation), arXiv:2606.27105v1,
p. 5. For `α ∈ ℕ₊`, a positive semidefinite `W̃` and a compact subgroup `G` of free unitaries, if
`C_{W̃,G,α} > 0` then every state satisfies `R(ρ) ≥ (‖ρ‖_{W̃,G,α} − C_{W̃,G,α})/(2C_{W̃,G,α})` (14).
`R` takes values in `[0, ∞]` (`inf ∅ = +∞`). The free set is a nonempty convex set of states. -/
theorem proposition_1 {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (hGF : IsFreeUnitaryGroup F G)
    (O : Matrix D D ℂ) (hO : O.PosSemidef) (α : ℕ) (hα : 1 ≤ α) (hC : 0 < weThreshold O G α F)
    (ρ : Matrix D D ℂ) (hρ : IsState ρ) :
    (((weNorm O G α ρ - weThreshold O G α F) / (2 * weThreshold O G α F) : ℝ) : EReal) ≤
      robustness F ρ := by sorry

end WitnessExpansion
