-- Prove2me | Theorems.hex_22.hex_19.Thm_SuperaddPerm_theorem_4_5
-- name    : SuperaddPerm.theorem_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:40.776908+00:00
-- url     : https://prove2.me/theorems/2219e7a3-5f64-5553-adb9-141958a98831
-- title:
--   Theorem 4.5 — random permutations: $\sup_A|\lambda_{\max}\Gamma^\sigma_N(A)-h_{K_{k,t}}(A)|\to0$ in probability and $\Pr\{\mathrm{err}_N(\sigma_N)\le\varepsilon\}\to1$
-- statement:
--   Let $k,m\ge2$, $1\le q<m$, $t=q/m$, and let $(R_\xi)\subseteq U(\ell)$ satisfy the rectangle trace identity. If $\sigma_N=(\sigma_{\xi,N})_{\xi\in\Theta}$ consists of independent uniform permutations of $[N]$, then
--
--   $$\sup_{A=A^*\in M_k,\ \|A\|\le1}\big|\lambda_{\max}(\Gamma^\sigma_N(A))-h_{K_{k,t}}(A)\big|\longrightarrow0\qquad(163)$$
--
--   in probability (for every $\varepsilon>0$ the probability that the supremum exceeds $\varepsilon$ tends to $0$). In particular, for every fixed $\varepsilon>0$, $\Pr\{\mathrm{err}_N(\sigma_N)\le\varepsilon\}\to1$ (164).
--
--   Differences from the source:
--   - encoding: independent uniform permutations σ_{ξ,N} of [N] → the uniform (normalized counting) measure on Θ → S_N, StrongConv.uniformProb; reason: the joint law of independent uniform permutations is the uniform law on S_N^Θ; same probabilities
--   - encoding: K_N = |+⟩^⊥ ⊆ ℂ^N, the corner P B(H^fin_N) P, its states and Φ^σ_N, Φ̄^σ_N → operators on ℂ^k ⊗ (ℂ^k ⊗ ℂ^m ⊗ ℂ^m ⊗ ℂ^N ⊗ ℂ^ℓ) built from the full permutation matrices and the projection Π_K = I − |+⟩⟨+|; P = P^σ_N ⊕ 0; corner states = density matrices ρ with PρP = ρ, Φ^σ_N(ρ) = Tr_E ρ; Φ^σ_N ⊗ Φ̄^σ_N acts on densities with (P ⊗ P̄)ρ(P ⊗ P̄) = ρ by Tr_{E⊗E}; reason: the permutation matrices commute with Π_K, so the construction restricts to the paper's on H^fin_N and is 0 off it; the state space of P B(H) P is exactly the set of densities supported in Ran P and (99) gives Φ(ρ) = Tr_E ρ; Φ̄ is the same construction for J̄_N, J̄_N J̄_N* = P̄; same channels, same Hmin
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 4.5, p. 24

import Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly

set_option autoImplicit false

namespace SuperaddPerm

open Matrix Filter Topology

/-- Theorem 4.5 (Random permutations), arXiv:2608.25961v2, p. 24. Let `k, m ≥ 2`, `1 ≤ q < m`,
`t = q/m`, and let `(R_ξ) ⊆ U(ℓ)` satisfy the rectangle trace identity. If
`σ_N = (σ_{ξ,N})_{ξ ∈ Θ}` consists of independent uniform permutations of `[N]` (the uniform
distribution on `S_N^Θ`), then
`sup_{A = A*, ‖A‖ ≤ 1} |λ_max(Γ^σ_N(A)) − h_{K_{k,t}}(A)| → 0` in probability (163), and for every
fixed `ε > 0`, `Pr{err_N(σ_N) ≤ ε} → 1` (164). -/
theorem theorem_4_5 (k m q ℓ : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (hq : 1 ≤ q) (hqm : q < m)
    (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (hR : IsPhaseFamily R) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => ε < supErrN q R σ))
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      StrongConv.uniformProb (fun σ : Theta k m → Equiv.Perm (Fin N) => errN q R σ ≤ ε))
      atTop (𝓝 1)) := by sorry

end SuperaddPerm
