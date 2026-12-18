-- Prove2me | Theorems.hex_06.hex_66.Thm_NeutronDiffQ_theorem_4
-- name    : NeutronDiffQ.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:05.387574+00:00
-- url     : https://prove2.me/theorems/0666d1ff-d7d8-5e3d-a7a6-44d7569ab82e
-- title:
--   Theorem 4 — fission matrix $C$ is block diagonal: a zero block and an $O(1)$-conditioned block
-- statement:
--   Assume the mesh $h=1/n$ is admissible (every cell lies in one material region). Let $B_0$ be the set of interior nodes all of whose incident cubes have $\nu\Sigma_f=0$, and $B_1$ the remaining nodes (proof of Theorem 4). Then the fission matrix $C_{\mathbf m\mathbf m'}=\int_\Omega\nu\Sigma_f\varphi_{\mathbf m}\varphi_{\mathbf m'}$ of Problem 4 is block diagonal with respect to $\mathrm{span}(B_0)\oplus\mathrm{span}(B_1)$:
--   1. $C_{\mathbf m\mathbf m'}=C_{\mathbf m'\mathbf m}=0$ for $\mathbf m\in B_0$, $\mathbf m'\in B_1$;
--   2. the $B_0$ block is identically $0$;
--   3. the $B_1$ block $C|_{B_1}$ is positive definite and $\kappa(C|_{B_1})=O(1)$ as $h\to0$ over admissible meshes, with a constant depending only on the data.
--
--   The zero block is later replaced by an identity block so that $C$ can be handled by the quantum algorithm.
--
--   **Formalization Note** $h=1/n$. If the region boundaries are such that no mesh is admissible, the statement holds vacuously; the paper assumes admissible meshes exist (Section III.B).
--
--   Differences from the source:
--   - reading: C is block-diagonal with blocks that are either identically 0 or have an O(1) condition number → three clauses for the blocks B0, B1 defined in the proof: no coupling, zero B0 block, positive definite B1 block with condition number ≤ K for admissible n ≥ N; reason: the theorem's sentence refers to the decomposition constructed in its proof; positive definiteness is Step 3 of the proof and makes the condition number meaningful
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 4, p. 14

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Theorem 4** (arXiv:2604.05098v2, p. 14). On admissible meshes, the fission matrix `C` of
Problem 4 is block diagonal with respect to `span(B0) ⊕ span(B1)`, where `B0` is the set of
interior nodes all of whose incident cubes have `νΣf = 0` and `B1` the rest:
1. `C` has no entries coupling `B0` and `B1`;
2. the `B0` block is identically zero;
3. the `B1` block is positive definite with condition number `O(1)` as `h = 1/n → 0`. -/
theorem theorem_4 (data : NeutronData) :
    (∀ n : ℕ, IsAdmissible data n →
      ∀ m ∈ zeroFissionNodes data n, ∀ m' ∉ zeroFissionNodes data n,
        fissionMat data n m m' = 0 ∧ fissionMat data n m' m = 0) ∧
    (∀ n : ℕ, IsAdmissible data n →
      ∀ m ∈ zeroFissionNodes data n, ∀ m' ∈ zeroFissionNodes data n,
        fissionMat data n m m' = 0) ∧
    (∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, IsAdmissible data n →
      (fissionBlockB1 data n).PosDef ∧ condNum (fissionBlockB1 data n) ≤ K) := by sorry

end NeutronDiffQ
