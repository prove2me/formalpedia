-- Prove2me | Theorems.hex_1e.hex_34.Thm_SutterCapApprox_claim_B_1
-- name    : SutterCapApprox.claim_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:46.393882+00:00
-- url     : https://prove2.me/theorems/1e3494ca-972d-5cb6-bf41-8276efcca8d1
-- title:
--   Claim B.1: strong duality between $P_\beta$ and $D_\beta$
-- statement:
--   Let $\rho_1,\dots,\rho_N$ be density matrices on $\mathbb C^M$, $s\ge0$, $S\ge0$ with $\{p\in\Delta_N:\langle p,s\rangle=S\}\neq\emptyset$, and $\beta\ge0$. Strong duality holds between
--   $$P_\beta:\ \max\ H(\sigma)-\sum_ip_iH(\rho_i)-\beta\varepsilon\ \text{ s.t. }\Big\|\sum_ip_i\rho_i-\sigma\Big\|_{op}\le\varepsilon,\ \langle p,s\rangle=S,\ p\in\Delta_N,\ \sigma\in D(H),\ \varepsilon\ge0$$
--   and $D_\beta:\ \min\{F(\lambda)+G(\lambda):\|\lambda\|_{tr}\le\beta,\lambda\in H^M\}$ with $F,G$ of (7): the minimum of $D_\beta$ is attained at some $\lambda^\star$ and equals the optimal value of $P_\beta$.
--
--   Differences from the source:
--   - reading: 'Strong duality holds between P_β and D_β' (β not quantified) → for every β ≥ 0: D_β attains its minimum and the optimal values are equal; reason: the proof applies it for β > ρ; β ≥ 0 is the range for which D_β is feasible
--   - encoding: optimal value of P_β (max) → EReal supremum; reason: nonempty feasible set; EReal avoids junk values
--   - encoding: G (and G_ν) as maxima over {p ∈ Δ_N : ⟨p, s⟩ = S} → hypothesis that this set is nonempty; reason: only excludes budgets for which the printed objects are undefined (maximum over an empty set)
--   - encoding: F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ (7) → its closed form log tr 2^{−λ} (9); reason: the equality is derived on p. 4 from Lemma 2.1
--   - encoding: the alphabet {1, …, N} and dim H = M → hypotheses 1 ≤ N, 1 ≤ M; reason: the paper's alphabet and Hilbert space are nonempty (density operators exist only for M ≥ 1)
--   - generalization: Assumption 2.4 (γ = min_x min spec ρ_x > 0, standing for the rest of the article and in force in Appendix B) → not assumed; reason: the claim holds for every channel (Sion's minimax on the compact convex sets {‖λ‖_tr ≤ β} and Δ_N × D(H), using −β‖X‖_op = min over ‖λ‖_tr ≤ β of ⟨λ, X⟩_F); on channels with γ > 0 it is the printed claim
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim B.1 (proof of Lemma 2.5), p. 26

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim B.1 (proof of Lemma 2.5), arXiv:1407.8202v1, p. 26. Strong duality holds between
`P_β : max H(σ) − ∑ᵢ pᵢ H(ρᵢ) − βε` s.t. `‖∑ᵢ pᵢ ρᵢ − σ‖_op ≤ ε`, `⟨p, s⟩ = S`, `p ∈ Δ_N`,
`σ ∈ D(H)`, `ε ≥ 0`, and `D_β : min F(λ) + G(λ)` s.t. `‖λ‖_tr ≤ β`, `λ ∈ H^M`: the minimum of
`D_β` is attained and equals the optimal value of `P_β`. -/
theorem claim_B_1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ i, SuperaddPerm.IsDensity (ρ i))
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : 0 ≤ S) (hfeas : (feasEq s S).Nonempty)
    (β : ℝ) (hβ : 0 ≤ β) :
    ∃ lamStar : Matrix (Fin M) (Fin M) ℂ, lamStar.IsHermitian ∧
      SuperaddPerm.traceNorm lamStar ≤ β ∧
      (∀ lam : Matrix (Fin M) (Fin M) ℂ, lam.IsHermitian → SuperaddPerm.traceNorm lam ≤ β →
        Fdual lamStar + Gdual ρ s S lamStar ≤ Fdual lam + Gdual ρ s S lam) ∧
      primalBeta ρ s S β = ((Fdual lamStar + Gdual ρ s S lamStar : ℝ) : EReal) := by sorry

end SutterCapApprox
