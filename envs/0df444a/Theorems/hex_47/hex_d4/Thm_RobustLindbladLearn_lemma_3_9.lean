-- Prove2me | Theorems.hex_47.hex_d4.Thm_RobustLindbladLearn_lemma_3_9
-- name    : RobustLindbladLearn.lemma_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:36.301099+00:00
-- url     : https://prove2.me/theorems/47d41cdc-b787-5c22-a309-63ec43f978aa
-- title:
--   Lemma 3.9 — guarded sparse inversion: Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ} and accepted errors ≤ γ when D₋(ε_L + ρ₊) ≤ γ
-- statement:
--   Lemma 3.9 (Guarded sparse inversion and error propagation), arXiv:2606.23652v2, pp. 20–21. Fix k ≥ 1, a decision threshold λ > 0 and a margin 0 < γ < λ; set Ω₋ = Ω_{λ−γ}, Ω₊ = Ω_{λ+γ}, D₋ = Σ_{ℓ=0}^k d_{Ω₋}^ℓ, ρ₊ = ρ_{Ω₊}. For every generator L with a local-positive k-local decomposition and ε_L-accurate local PTM estimates (every nonempty S, |S| ≤ k, A_S, B_S ∈ P_S) with D₋(ε_L + ρ₊) ≤ γ, Algorithm 2 run with threshold λ outputs Ω̂_λ with Ω₊ ⊆ Ω̂_λ ⊆ Ω₋, and every accepted estimate satisfies |χ̂_{P,Q} − χ_{P,Q}| ≤ γ. Algorithm 2 is a straight-line real-RAM program of at most C n^k operations (O_k(n^k + 2^k|Ω̂_λ|) = O_k(n^k); declared unit-cost model).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: Algorithm 2 with correction registers → alg2Set/alg2Est: the corrected estimate subtracts the accepted (|χ̃| > λ) strict diagonal extensions, computed by a fuel-k recursion; reason: registers are only read at R(S_v, P_S, Q_S), which collect exactly the accepted strict diagonal extensions of v; same output
--   - encoding: O_k(n^k + 2^k|Ω̂_λ|) = O_k(n^k) → program length ≤ C n^k; reason: a straight-line program has a fixed length; the source's final bound O_k(n^k)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Lemma 3.9, pp. 20–21

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Lemma 3.9 (Guarded sparse inversion and error propagation), arXiv:2606.23652v2, pp. 20–21.
Fix `k ≥ 1`, a decision threshold `λ > 0` and a margin `0 < γ < λ`; set `Ω₋ = Ω_{λ−γ}`,
`Ω₊ = Ω_{λ+γ}`, `D₋ = Σ_{ℓ=0}^k d_{Ω₋}^ℓ`, `ρ₊ = ρ_{Ω₊}`. For every generator `L` with a
local-positive `k`-local decomposition and `ε_L`-accurate local PTM estimates (every nonempty
`S`, `|S| ≤ k`, `A_S, B_S ∈ P_S`) with `D₋(ε_L + ρ₊) ≤ γ`, Algorithm 2 run with threshold `λ`
outputs `Ω̂_λ` with `Ω₊ ⊆ Ω̂_λ ⊆ Ω₋`, and every accepted estimate satisfies
`|χ̂_{P,Q} − χ_{P,Q}| ≤ γ`. Algorithm 2 is a straight-line real-RAM program of at most `C n^k`
operations (`O_k(n^k + 2^k|Ω̂_λ|) = O_k(n^k)`; declared unit-cost model). -/
theorem lemma_3_9 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (n : ℕ) (D : Decomp n) (lam γ εL : ℝ) (Lh : Arr n), 0 < γ → γ < lam →
      PTMAcc k εL (genK k D) Lh →
      (DO k (OmegaT k (chi (genK k D)) (lam - γ)) : ℝ) *
          (εL + rhoO k (chi (genK k D)) (OmegaT k (chi (genK k D)) (lam + γ))) ≤ γ →
      OmegaT k (chi (genK k D)) (lam + γ) ⊆ alg2Set k lam Lh ∧
      alg2Set k lam Lh ⊆ OmegaT k (chi (genK k D)) (lam - γ) ∧
      ∀ v ∈ alg2Set k lam Lh, ‖alg2Est k lam Lh v.1 v.2 - chi (genK k D) v.1 v.2‖ ≤ γ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (lam : ℝ), 0 < lam →
      SLPComputes (fun _ : Arr n => True) (encPTM k) (decSetArr k) (SetArrAgree k)
        (fun Lh => (alg2Set k lam Lh, alg2Est k lam Lh)) (C * (n : ℝ) ^ k) := by sorry

end RobustLindbladLearn
