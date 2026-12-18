-- Prove2me | Theorems.hex_34.hex_51.Thm_OptLindbladSim_proposition_4_1
-- name    : OptLindbladSim.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:53:24.142914+00:00
-- url     : https://prove2.me/theorems/345110ef-d12f-5a94-b66e-32fa5c878630
-- title:
--   Proposition 4.1 — one-query transducer for the full product: S(ψ ⊕ Γψ) = W_Jψ ⊕ Γψ and Γ†Γ ⪯ τI for S = (G_{J−1}⋯G_0)Q
-- statement:
--   Let $J\ge1$, $t\ge0$, $\delta=t/J$, $\alpha_H,\alpha_B>0$, $\tau=(\alpha_H+\alpha_B^2)t$, and let $(U_H,U_B)$ satisfy (4)-(5) for $H$ and $B$. The transducer $S=(G_{J-1}\cdots G_0)Q$ of (65), whose only oracle-dependent factor is the single controlled application $Q=I_{\mathcal H_J}\oplus\bigoplus_j(I_{R<j}\otimes\Omega)$ of $\Omega$ (64), is unitary and satisfies $S(\psi_0\oplus\Gamma\psi)=W_J\psi\oplus\Gamma\psi$ for every $\psi$ (62), where $\Gamma$ is the catalyst (61) and $\psi_0=|0\cdots0\rangle\otimes\psi$; moreover $\Gamma^\dagger\Gamma\preceq\tau I$ (63).
--
--   Differences from the source:
--   - reading: "There is a unitary S using one controlled application of Ω" → the S of (65), S = (G_{J−1}⋯G_0)Q with Q = I ⊕ ⊕_j (I_{R<j} ⊗ Ω) of (64) as its only oracle-dependent factor; reason: the brief requires the statement for the constructed S (Sections 5-6 and Appendix A are about this S); Q is one controlled Ω by the convention of Section 1.1 (p. 21)
--   - generalization: H_S = (ℂ²)^{⊗s}, ancilla registers A_H, A_B of qubits with |0⟩ = |0…0⟩ → arbitrary finite index types ι, AH, AB with distinguished basis states oH, oB; reason: the argument never uses the qubit structure; the qubit registers are the instance ι = Bits s, AH = Bits a_H, AB = Bits a_B
--   - encoding: H_j ⊆ H_J, K_j = R_{<j} ⊗ H_priv,j, the identification (59) → label strings Fin J → Fin (m+1) vanishing from position j; K as a Σ-type over j; reason: a choice of basis; the fixed factors |0⟩_{E_r} are the zero labels
--   - encoding: vector identities "for every ψ" → matrix identities between the corresponding linear maps (Matrix.fromRows stacks the components of a direct sum); reason: a linear identity holds for every ψ exactly when the matrices agree
--   - encoding: Γ†Γ ⪯ τI → (τ·I − Γ†Γ).PosSemidef with τ = (α_H + α_B²)t; reason: definition of the Loewner order
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Proposition 4.1, p. 21

import Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Proposition 4.1 (One-query transducer for the full product), arXiv:2609.18757v2, p. 21: for
`J ≥ 1`, `δ = t/J`, `τ = αt` and every oracle pair satisfying (4)-(5), the transducer
`S = (G_{J−1} ⋯ G_0)Q` of (65), whose only oracle-dependent factor is the one controlled application
`Q = I ⊕ ⊕_j (I_{R<j} ⊗ Ω)` of `Ω` (64), is unitary, `S(ψ ⊕ Γψ) = W_Jψ ⊕ Γψ` (62) with `Γ` of (61),
and `Γ†Γ ⪯ τI` (63). -/
theorem proposition_4_1 {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (hJ : 1 ≤ J)
    (oH : AH) (oB : AB) (t αH αB : ℝ) (ht : 0 ≤ t) (hαH : 0 < αH) (hαB : 0 < αB)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    unitary (Strans J oH oB (t / J) αH αB UH UB) ∧
    Strans J oH oB (t / J) αH αB UH UB *
        Matrix.fromRows embed0 (GammaT J oH oB (t / J) αH αB H L UH UB) =
      Matrix.fromRows (WJ J (t / J) H L) (GammaT J oH oB (t / J) αH αB H L UH UB) ∧
    (((alphaTot αH αB * t : ℝ) : ℂ) • (1 : Op ι) -
      (GammaT J oH oB (t / J) αH αB H L UH UB)ᴴ *
        GammaT J oH oB (t / J) αH αB H L UH UB).PosSemidef := by sorry

end OptLindbladSim
