-- Prove2me | Theorems.hex_16.hex_f9.Thm_SelfTestG5_lemma_C_1
-- name    : SelfTestG5.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:38:19.762999+00:00
-- url     : https://prove2.me/theorems/16f999bf-4600-5d1f-92c5-26232a726a33
-- title:
--   Lemma C.1 — a perfect strategy splits each support as $(\mathbb C^4\otimes K)\oplus L$ with $\Omega=\sum_{i<4}|ii\rangle\eta+\phi$ and Alice's high effects the Table 1 projections
-- statement:
--   Fix a perfect finite-dimensional strategy, a purification $\Omega\in H_A\otimes H_B\otimes H_E$ of its state, and compress every effect to the support of the corresponding reduced state ($A_{xa}=s_AM_{a|x}s_A$, $B_{yb}=s_BN_{b|y}s_B$). There are local identifications, on the reduced-state supports, $H_X=(\mathbb C^4\otimes K_X)\oplus L_X$ ($X=A,B$), under which $P_i$ (C.1) and $Q_i=B_{0i}$ are the coordinate projections and
--
--   $$\Omega=\sum_{i=0}^3|ii\rangle\eta+\phi,\qquad\eta\in K_A\otimes K_B\otimes H_E,\ \phi\in L_A\otimes L_B\otimes H_E\quad\text{(C.3)}.$$
--
--   Alice's effects at questions zero and one that are supported in the first four components are the corresponding projections in Table 1, tensored with the residual identity; her remaining effects there ($A_{04}$, $A_{10}$) are the projection onto $L_A$. The same high-component identification holds for outcomes zero and one at questions two and three.
--
--   Differences from the source:
--   - encoding: finite-dimensional strategy $(\rho, M, N)$ on Hilbert spaces $H_A$, $H_B$ → a `QuantumParallelRepetition.Strategy G5`: arbitrary finite index types, density matrix, one POVM per question; $p=\mathrm{Re}\,\mathrm{Tr}[\rho(M\otimes N)]$; reason: every finite-dimensional Hilbert space is $\mathbb C^n$; the trace is real for positive operators
--   - encoding: $K_A$, $K_B$, $H_E$ finite-dimensional Hilbert spaces → $K_X=\mathbb C^{k_X}$, $H_E$ any finite index type; a purification is $\Omega$ with $\mathrm{Tr}_E|\Omega\rangle\langle\Omega|=\rho$; reason: finite-dimensional spaces up to isometry
--   - encoding: identifications of the supports with $(\mathbb C^4\otimes K_X)\oplus L_X$, compressed effects on the supports → matrices $C_X$ with $C_XC_X^\dagger=I$, $C_X^\dagger C_X=s_X$; compressed effects $sMs$ on the whole space; Alice's effects as $(A^\star_{xa}|_{\mathbb C^4}\otimes I)\oplus(A^\star_{xa})_{44}I_{L_A}$ for $x\le1$ or $a\le1$; reason: a unitary from the support onto the block space is exactly such a partial isometry; the block form is the Table 1 projection tensored with $I_{K_A}$, and the projection onto $L_A$ for $A_{04}$, $A_{10}$
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma C.1, p. 24–25

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_46.hex_47.Def_SelfTestG5_Support

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma C.1** (arXiv:2609.24349v1, pp. 24–25). Fix a perfect finite-dimensional strategy, a
purification `Ω` of its state, and compress every effect to the support of the corresponding
reduced state (`A_xa = s_A M_{a|x} s_A`, `B_yb = s_B N_{b|y} s_B`). There are local
identifications, on the reduced-state supports, `H_X = (ℂ⁴ ⊗ K_X) ⊕ L_X` (`X = A, B`), under which
`P_i` (C.1) and `Q_i = B_{0i}` are the coordinate projections and
`Ω = Σ_{i=0}^3 |ii⟩ η + ϕ` with `η ∈ K_A ⊗ K_B ⊗ H_E`, `ϕ ∈ L_A ⊗ L_B ⊗ H_E` (C.3); Alice's
effects at questions zero and one supported in the first four components are the Table 1
projections tensored with the residual identity, her remaining effects there are the projection onto
`L_A`, and the same high-component identification holds for outcomes zero and one at questions two
and three. -/
theorem lemma_C_1 (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω) (sA : Matrix S.Alice S.Alice ℂ)
    (sB : Matrix S.Bob S.Bob ℂ) (hsA : IsSupportProj sA (reducedA S.state.matrix))
    (hsB : IsSupportProj sB (reducedB S.state.matrix)) :
    ∃ (kA lA kB lB : ℕ) (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) S.Alice ℂ)
      (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) S.Bob ℂ)
      (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ),
      IsC1Identification (fun x a => sA * (S.aliceMeasurement x).effect a * sA)
        (fun y b => sB * (S.bobMeasurement y).effect b * sB) sA sB Ω CA CB η ϕ := by sorry

end SelfTestG5
