-- Prove2me | Theorems.hex_30.hex_a8.Thm_SuperaddPerm_proposition_3_1
-- name    : SuperaddPerm.proposition_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:30.004979+00:00
-- url     : https://prove2.me/theorems/30a835d8-b3a4-5e1f-842a-b50c4f294962
-- title:
--   Proposition 3.1 — identification of $\Gamma_\infty$ with the free compression: $(A_{k,m},\tau)\cong(A_\infty,\varphi_\infty)$, $O_{\Gamma_\infty}=K_{k,t}$, $H_{\min}(\Phi_\infty)=H^*(k,t)$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$ and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. There is a normal, trace-preserving $*$-isomorphism $\Psi:(A_{k,m},\tau)\to(A_\infty,\varphi_\infty)$ (112) that carries the canonical copies of $M_k$ and $M_m$ to $\pi_{k,\infty}(M_k)$ and $\pi_{m,\infty}(M_m)$. In particular $\Psi(p)=P_\infty$, and $\Psi$ restricts to an isomorphism $(M_{k,t},\tau_p)\cong(M_\infty,\tau_\infty)$ (113) that intertwines $\Gamma_{k,t}(A)=pAp$ and $\Gamma_\infty$. Consequently
--
--   $$O_{\Gamma_\infty}=K_{k,t},\qquad H_{\min}(\Phi_\infty)=H^*(k,t).\qquad(114)$$
--
--   Here $(A_{k,m},\tau)$ is any model of $(M_k,\mathrm{tr}_k)*(M_m,\mathrm{tr}_m)$ and $p$ is the copy of $p_q$ in its second factor; the statement also asserts that $(A_\infty,\varphi_\infty)$ with $\pi_{k,\infty},\pi_{m,\infty}$ is itself such a model.
--
--   Differences from the source:
--   - reading: (A_{k,m}, τ) = (M_k, tr_k) * (M_m, tr_m) and the isomorphism Ψ → (A∞, φ∞, π_{k,∞}, π_{m,∞}) is a model of the free product, and every model (A, τ, ι_k, ι_m) admits Ψ with the stated properties; reason: Mathlib has no reduced free product; the paper characterizes it by this universal property (p. 14)
--   - generalization: R_ξ the clock unitaries (88) of Section 3.1 used in (101) → any unitary family R satisfying the rectangle trace identity (115); reason: Section 4 states its results for every such family (p. 21) and Theorem 4.13 uses the family (185); the clock family is one instance (Lemma 3.2)
--   - encoding: (M_{k,t}, τ_p) ≅ (M∞, τ∞) intertwining Γ_{k,t} and Γ∞; St(M∞) the full state space → Ψ maps p A p bijectively onto M∞ with τ∞(Ψ x) = t⁻¹ τ(x) and Ψ(p ι_k(A) p) = Γ∞(A); states as linear functionals on M∞ with ω(x*x) ≥ 0 and ω(P∞) = 1; H∞ with ℓ²(F_Θ) as last factor; reason: restriction of a trace-preserving *-isomorphism to the corner; same objects
--   - encoding: every model of (M_k, tr_k) * (M_m, tr_m) → every model acting on a Hilbert space in Lean's Type (universe 0); reason: universe convention; every model is isomorphic to one on its separable GNS space
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Proposition 3.1, p. 18

import Definitions.hex_d2.hex_61.Def_SuperaddPerm_OperatorAlgebra

set_option autoImplicit false

namespace SuperaddPerm

open Matrix

/-- Proposition 3.1 (Identification with free compression), arXiv:2608.25961v2, p. 18. Let
`k, m ≥ 2`, `1 ≤ q < m`, `t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity.
`(A∞, φ∞)` with `π_{k,∞}`, `π_{m,∞}` is a model of `(A_{k,m}, τ) = (M_k, tr_k) * (M_m, tr_m)`, and
for every model `(A, τ, ι_k, ι_m)` there is a normal trace-preserving `*`-isomorphism
`Ψ : (A, τ) → (A∞, φ∞)` (112) carrying the canonical copies of `M_k`, `M_m` to `π_{k,∞}(M_k)`,
`π_{m,∞}(M_m)`. In particular `Ψ(p) = P∞` for `p = ι_m(p_q)`, and `Ψ` restricts to an isomorphism
`(M_{k,t}, τ_p) ≅ (M∞, τ∞)` (113), `M_{k,t} = pAp`, `τ_p = t⁻¹τ`, intertwining `Γ_{k,t}(A) = pAp`
and `Γ∞`. Consequently `O_{Γ∞} = K_{k,t}` and `Hmin(Φ∞) = H*(k,t)` (114). -/
theorem proposition_3_1 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R) :
    IsFreeProductModel k m (Ainf R) phiInf (piKinf m ℓ) (piMinf R) ∧
    (∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (A : Set (K →L[ℂ] K)) (τ : (K →L[ℂ] K) → ℂ)
      (ιk : Matrix (Fin k) (Fin k) ℂ → (K →L[ℂ] K)) (ιm : Matrix (Fin m) (Fin m) ℂ → (K →L[ℂ] K)),
      IsFreeProductModel k m A τ ιk ιm →
        ∃ Ψ : (K →L[ℂ] K) → (Hinf k m ℓ →L[ℂ] Hinf k m ℓ),
          IsTraceIso A τ (Ainf R) phiInf Ψ ∧
          (∀ X, Ψ (ιk X) = piKinf m ℓ X) ∧ (∀ Y, Ψ (ιm Y) = piMinf R Y) ∧
          Ψ (ιm (pq m q)) = Pinf q R ∧
          Set.BijOn Ψ ((fun x => ιm (pq m q) * x * ιm (pq m q)) '' A) (Minf q R) ∧
          (∀ x ∈ (fun x => ιm (pq m q) * x * ιm (pq m q)) '' A,
            tauInf m q (Ψ x) = ((m : ℂ) / q) * τ x) ∧
          ∀ X : Matrix (Fin k) (Fin k) ℂ,
            Ψ (ιm (pq m q) * ιk X * ιm (pq m q)) = GammaInf q R X) ∧
    outputBodyInf q R = Kbody k ((q : ℝ) / m) ∧
    hminInf q R = Hstar k ((q : ℝ) / m) := by sorry

end SuperaddPerm
