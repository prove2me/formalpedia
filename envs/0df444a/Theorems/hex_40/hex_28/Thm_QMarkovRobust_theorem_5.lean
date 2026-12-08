-- Prove2me | Theorems.hex_40.hex_28.Thm_QMarkovRobust_theorem_5
-- name    : QMarkovRobust.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:07.606402+00:00
-- url     : https://prove2.me/theorems/4028e90f-8697-54ee-83a6-c7070d8e4e51
-- title:
--   Theorem 5 — $S(\rho_A)\le\Delta(\psi)\le2S(\rho_A)$ when $\rho_{AC}$ is supported on the (anti)symmetric subspace
-- statement:
--   Let $A$ and $C$ be systems of the same dimension $d$, and let $B$ be any finite-dimensional system. For every pure state $\psi_{ABC}$ such that $\rho_{AC}=\operatorname{Tr}_B\psi_{ABC}$ is supported on the symmetric subspace of $AC$ or on the antisymmetric subspace,
--   $$S(\rho_A)\le\Delta(\psi)\le2S(\rho_A)$$
--   (bits).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces A, B, C (p. 4) → finite index types A, B, C : Type; operators on A ⊗ B ⊗ C are complex matrices indexed by A × (B × C); reason: every finite-dimensional space is ℂ^n for a finite index set; register order A, B, C fixed for the mission
--   - encoding: S(ρ) = −Tr ρ log ρ with log the binary logarithm (p. 1) → vnEntropy ρ = −Re Tr(ρ · cfc (Real.logb 2) ρ); Real.logb 2 0 = 0 gives 0 log 0 = 0; reason: the trace is real on Hermitian operators; same value on every state
--   - encoding: infimum over Markov states µ on all finite-dimensional extensions Â ⊇ A, B̂ ⊇ B, Ĉ ⊇ C, ρ carried along the embeddings (Eq. (25), p. 5) → Delta ρ = ⨅ over a b c : ℕ, isometries V_A : A → ℂ^a, V_B : B → ℂ^b, V_C : C → ℂ^c and Markov µ on Fin a × Fin b × Fin c of relEnt ((V_A ⊗ V_B ⊗ V_C) ρ (V_A ⊗ V_B ⊗ V_C)†) µ, in EReal; reason: every finite-dimensional extension with its isometric embedding is unitarily equivalent to some ℂ^n with an isometry, and D is unitarily invariant; dimensions are unbounded as in the paper
--   - encoding: a pure state ψ_ABC → a unit vector ψ (star ψ ⬝ᵥ ψ = 1) and its density matrix pureState ψ = |ψ⟩⟨ψ|; Δ(ψ) means Delta (pureState ψ); reason: standard identification of pure states with unit vectors
--   - encoding: A and C systems of the same dimension d (identified for the swap) → A = C = Fin d, so the swap F|a⟩|c⟩ = |c⟩|a⟩ uses the common basis; reason: the paper's symmetric subspace presupposes this identification
--   - reading: ρ_AC 'supported on' the symmetric (antisymmetric) subspace → Π_+ ρ_AC Π_+ = ρ_AC ∨ Π_- ρ_AC Π_- = ρ_AC with Π_± = (1 ± F)/2; reason: for a positive semidefinite ρ_AC this is range ρ_AC ⊆ range Π_±
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Theorem 5, p. 11

import Mathlib
import Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta
import Definitions.hex_4c.hex_f7.Def_QMarkovRobust_Symmetric

namespace QMarkovRobust

/-- Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Theorem 5 (PDF p. 11), Eq. (59). Let `A`
and `C` both have dimension `d` (`ℂ^d`, identified through the same basis) and `B` be any finite
system. For every pure state `ψ_ABC` whose marginal `ρ_AC = Tr_B ψ_ABC` is supported on the
symmetric subspace (`Π_+ ρ_AC Π_+ = ρ_AC`) or on the antisymmetric subspace
(`Π_- ρ_AC Π_- = ρ_AC`) of `AC`: `S(ρ_A) ≤ Δ(ψ) ≤ 2 S(ρ_A)` (bits). -/
theorem theorem_5 {B : Type} [Fintype B] [DecidableEq B] (d : ℕ)
    (ψ : Fin d × B × Fin d → ℂ) (hψ : IsUnitVec ψ)
    (hsupp : symProj d * margAC (pureState ψ) * symProj d = margAC (pureState ψ) ∨
      antiProj d * margAC (pureState ψ) * antiProj d = margAC (pureState ψ)) :
    ((vnEntropy (margA (pureState ψ)) : ℝ) : EReal) ≤ Delta (pureState ψ) ∧
      Delta (pureState ψ) ≤ 2 * ((vnEntropy (margA (pureState ψ)) : ℝ) : EReal) := by sorry

end QMarkovRobust
