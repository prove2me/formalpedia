-- Prove2me | Theorems.hex_1a.hex_ce.Thm_NeutronDiffQ_lemma_25
-- name    : NeutronDiffQ.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:44.50047+00:00
-- url     : https://prove2.me/theorems/1aced219-e7e4-5478-878f-34d84499a78d
-- title:
--   Lemma 25 — $A=T_h^T(S_a\otimes I_8)T_h$ and $C=T_h^T(S_f\otimes I_8)T_h$
-- statement:
--   Let $h=1/n$ be an admissible mesh (each cell inside one material region). The absorption and fission matrices of Problem 4 factor through the cell-local orthonormal basis:
--   $$A=T_h^T(S_a\otimes I_8)T_h\ \text{(D31)},\qquad C=T_h^T(S_f\otimes I_8)T_h\ \text{(D32)},$$
--   and equivalently
--   $$A/h^3=\tilde T_h^T(S_a\otimes I_8)\tilde T_h\ \text{(D33)},\qquad C/h^3=\tilde T_h^T(S_f\otimes I_8)\tilde T_h\ \text{(D34)},$$
--   with $S_a,S_f$ the diagonal matrices of cell values, $T_h=\pi_l^T(R_{L,1D}\otimes R_{L,1D}\otimes R_{L,1D})$ and $\tilde T_h=h^{-3/2}T_h$.
--
--   This factorization is what makes $A$ and $C$ efficiently block-encodable.
--
--   **Formalization Note** $h=1/n$. If the region boundaries are such that no mesh is admissible, the statement holds vacuously; the paper assumes admissible meshes exist (Section III.B).
--
--   Differences from the source:
--   - encoding: the permutation π_l and the cell ordering c_111, c_112, … (last index fastest) → rows of T_h indexed by cell-first pairs ((p, q, r), (s₁, s₂, s₃)) of a finite index type; reason: π_lᵀ is exactly this regrouping; the identities do not depend on how the index set is enumerated
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 25, p. 47

import Mathlib
import Definitions.hex_a6.hex_f3.Def_NeutronDiffQ_ChangeBasis

open scoped Matrix Kronecker

namespace NeutronDiffQ

/-- **Lemma 25** (arXiv:2604.05098v2, p. 47). On an admissible mesh `h = 1/n`, the matrices `A`
and `C` of Problem 4 satisfy
`A = T_hᵀ (S_a ⊗ I_8) T_h` (D31), `C = T_hᵀ (S_f ⊗ I_8) T_h` (D32), and equivalently
`A/h³ = T̃_hᵀ (S_a ⊗ I_8) T̃_h` (D33), `C/h³ = T̃_hᵀ (S_f ⊗ I_8) T̃_h` (D34). -/
theorem lemma_25 (data : NeutronData) (n : ℕ) (hn : IsAdmissible data n) :
    absorbMat data n =
      (Th n)ᵀ * (cellDiag data.Sa n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n ∧
    fissionMat data n =
      (Th n)ᵀ * (cellDiag data.nuSf n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) * Th n ∧
    ((1 / (n : ℝ)) ^ 3)⁻¹ • absorbMat data n =
      (Ttilde n)ᵀ * (cellDiag data.Sa n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) *
        Ttilde n ∧
    ((1 / (n : ℝ)) ^ 3)⁻¹ • fissionMat data n =
      (Ttilde n)ᵀ * (cellDiag data.nuSf n ⊗ₖ (1 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ)) *
        Ttilde n := by sorry

end NeutronDiffQ
