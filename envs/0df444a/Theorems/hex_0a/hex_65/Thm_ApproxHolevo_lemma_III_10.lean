-- Prove2me | Theorems.hex_0a.hex_65.Thm_ApproxHolevo_lemma_III_10
-- name    : ApproxHolevo.lemma_III_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:46.391331+00:00
-- url     : https://prove2.me/theorems/0a652e49-9118-5e34-8c40-5275e0cb82f6
-- title:
--   Lemma III.10: for fixed overcomplete $S$, $\mathrm{Had}_S(\mathcal N)$ is the optimal value of the SDP (15)
-- statement:
--   For a quantum channel $\mathcal N:A\to B$ and a fixed overcomplete set $S=\{|\psi_k\rangle_A\}_{k}$ ($\sum_k|\psi_k\rangle\langle\psi_k|=1_A$, $K=|B|$ vectors), $\mathrm{Had}_S(\mathcal N)$ is the solution of the SDP (15): minimize $\mu$ subject to $\operatorname{Tr}_BZ_{AB}\le\mu1_A$, $Z_{AB}\ge\mathcal N_{AB}-O^\Gamma_{AB}$, $Z_{AB}\ge0$, $\Gamma\ge0$, $\langle k|\Gamma|k\rangle=1$ for all $k$, where $O^\Gamma_{AB}=\sum_{i,j,k,l}(\Gamma*[|i\rangle\langle j|]_S)_{kl}|i\rangle\langle j|_A\otimes|k\rangle\langle l|_B$.
--
--   Differences from the source:
--   - reading: "is the solution to the SDP" → IsLeast: Had_S(N) is feasible and a lower bound of the feasible μ; reason: the solution of a minimization is its attained optimal value
--   - reading: S = {|ψ_k⟩}_k with K elements → S indexed by B (K = |B|); reason: footnote 2 assumes |B| = K = |E|, and Γ ∗ [ρ]_S must be an operator on B
--   - reading: Had_S defined through Γ† ∗ [ρ]_S (Eq. (12)), while (11) gives Γᵀ ∗ [ρ]_S → Γ ∗ [ρ]_S, as in O^Γ of (15); reason: Γ = Γ† for Γ ≥ 0 and the admissible Γ form a transpose-closed set, so H_S and Had_S are the same under every convention
--   - encoding: Loewner inequalities X ≤ Y → Y − X positive semidefinite; reason: definition of the Loewner order
--   - encoding: Had_S(N) = min_{M ∈ H_S} ½‖N − M‖⋄ (Eq. (14)) → sInf of the distances over admissible Γ; reason: the set is nonempty (Γ = 1) and bounded below by 0
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
--   - reading: quantum systems A (finite-dimensional Hilbert spaces carrying states) → A nonempty ([Nonempty A]); reason: states exist only for dim H_A ≥ 1; for a 0-dimensional A the statement degenerates (the SDP feasible set is all of ℝ, resp. the channel divergence and χ over an empty set of states are −∞ / 0) and is not the paper's claim
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Lemma III.10, p. 9

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Lemma III.10**, arXiv:1709.01111v3, p. 9. For a fixed overcomplete set
`S = {|ψ_k⟩_A}_k` (`∑_k |ψ_k⟩⟨ψ_k| = 1_A`, `K = |B|` vectors), `Had_S(N)` is the solution (the
attained minimum) of the SDP (15): minimize `μ` subject to `Tr_B Z_{AB} ≤ μ 1_A`,
`Z_{AB} ≥ N_{AB} − O^Γ_{AB}`, `Z_{AB} ≥ 0`, `Γ ≥ 0`, `⟨k|Γ|k⟩ = 1` for all `k`, where
`O^Γ_{AB} = ∑_{i,j,k,l} (Γ ∗ [|i⟩⟨j|]_S)_{kl} |i⟩⟨j|_A ⊗ |k⟩⟨l|_B`. -/
theorem lemma_III_10 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N)
    (ψ : B → A → ℂ) (hψ : IsOvercomplete ψ) :
    IsLeast {μ : ℝ | ∃ (Z : Matrix (A × B) (A × B) ℂ) (Γ : Matrix B B ℂ),
        ((μ : ℂ) • (1 : Matrix A A ℂ) - ptraceR Z).PosSemidef ∧
        (Z - (choi N - Matrix.of fun p q : A × B =>
          Γ p.2 q.2 * matRep ψ (Matrix.single p.1 q.1 1) p.2 q.2)).PosSemidef ∧
        Z.PosSemidef ∧ Γ.PosSemidef ∧ ∀ k, Γ k k = 1}
      (hadSParam ψ N) := by sorry

end ApproxHolevo
