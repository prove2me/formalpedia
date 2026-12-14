-- Prove2me | Theorems.hex_2f.hex_74.Thm_DepthOneCSS_eq_18
-- name    : DepthOneCSS.eq_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:32.531374+00:00
-- url     : https://prove2.me/theorems/2f74316e-4cb4-5977-acd5-f1859969a2b4
-- title:
--   Eq. (18) — the parity layer transfers every diagonal seed gate: $D_\oplus W = W(D\otimes I)$ for every twist and kernel
-- statement:
--   Let $S=\mathrm{CSS}(S_X,S_Z)$ (seed, qubits $\sigma$) and $K=\mathrm{CSS}(K_X,K_Z)$ (kernel, qubits $\kappa$) be positive CSS codes, $M\in\mathbb F_2^{\sigma\times\kappa}$, $N\in\mathbb F_2^{\kappa\times\sigma}$ arbitrary, and $W=U_MV_N$ the coupling. Let $D=\mathrm{diag}(e^{i\varphi(s)})$ be any seed gate diagonal in the computational basis and $D_\oplus$ its parity layer, multiplying $|x\rangle$ by $e^{i\varphi(p(x))}$ where $p(x)_i=x_i+\sum_q M_{iq}x_q$ is the parity of $x$ on $F_i$. Then, on the full Hilbert space,
--   $$D_\oplus W=W\,(D\otimes I).$$
--   Consequently, if $D$ is a logical gate of the seed (it preserves the seed code space), $D_\oplus$ preserves $Q=W(S\otimes K)$ and $D_\oplus W(\psi\otimes\chi)=W(D\psi\otimes\chi)$ for all code vectors $\psi$ of $S$ and $\chi$ of $K$: it acts on the seed's logical qubits as $D$ does and as the identity on any logical qubits of the kernel.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: W = U_M V_N, products of CNOTs → basis permutations (s,u) ↦ (s + Mu, u) and (s,u) ↦ (s, u + Ns), W = U_M V_N with V_N applied first; reason: each circuit is a product of commuting CNOTs, whose product acts exactly so on basis states
--   - encoding: D = f(Z_1, …, Z_m), a seed gate diagonal in the computational basis → D = diagPhase φ for an arbitrary phase function φ : 𝔽₂^σ → ℝ; reason: every diagonal unitary has this form; same instances
--   - reading: D⊕ preserves Q, has the logical action of D and acts as the identity on the kernel's logical qubits → D⊕ maps W(S ⊗ K) into itself and D⊕ W(ψ ⊗ χ) = W(Dψ ⊗ χ) for all code vectors ψ of S, χ of K, when D preserves the seed code space; reason: the encoded product states span Q, so this is the logical action on seed and kernel logical qubits
-- source:
--   arXiv:2610.06730v1, Eq. (18) (Section IV C, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eq. (18) (Sec. IV C, p. 7; Appendix A 3, p. 15) — main goal. Let `D` be a seed gate diagonal
in the computational basis, `D|s⟩ = e^{iφ(s)}|s⟩`, and `D⊕` its parity layer (phase `e^{iφ(p(x))}`,
`p(x)_i` the parity of `x` on `F_i`). For every twist `N`, every `M` and every kernel,
`D⊕ W = W (D ⊗ I)` on the full Hilbert space. Hence, if `D` is a logical gate of the seed (it
preserves the seed code space), `D⊕` preserves `Q = W(S ⊗ K)`, acts on the seed's logical qubits
as `D` does and as the identity on any logical qubits of the kernel:
`D⊕ W(ψ ⊗ χ) = W(Dψ ⊗ χ)` for all code vectors `ψ` of `S` and `χ` of `K`. -/
theorem eq_18 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (φ : BVec σ → ℝ) :
    parityLayer M φ * opW M N = opW M N * onLeft (diagPhase φ) ∧
    (PreservesCode S (diagPhase φ) →
      (∀ ψ ∈ coupledSpace S K M N, parityLayer M φ *ᵥ ψ ∈ coupledSpace S K M N) ∧
      ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        parityLayer M φ *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (diagPhase φ *ᵥ ψ) χ) := by sorry

end DepthOneCSS
