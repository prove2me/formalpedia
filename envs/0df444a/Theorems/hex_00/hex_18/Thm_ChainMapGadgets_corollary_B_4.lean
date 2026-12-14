-- Prove2me | Theorems.hex_00.hex_18.Thm_ChainMapGadgets_corollary_B_4
-- name    : ChainMapGadgets.corollary_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:29:01.55878+00:00
-- url     : https://prove2.me/theorems/001818d8-8012-51dc-8c64-647803fb72b2
-- title:
--   Corollary B.4 — vec restricts to a linear isomorphism $\mathrm{Diag}_1(B,A)\cong\ker P_{\mathrm{CZ}}$
-- statement:
--   Let $A$, $B$ be CSS codes, $N_B^\vee$ any matrix whose columns form a basis of $\ker(\partial_2^B)^{\mathsf T}$ and $U_A$ any matrix whose columns form a basis of $\ker((\partial_2^A)^{\mathsf T})$, and $P_{\mathrm{CZ}}=\begin{pmatrix}(N_B^\vee)^{\mathsf T}\otimes\partial_1^A\\\partial_1^B\otimes U_A^{\mathsf T}\end{pmatrix}$ (87). Then the restricted vectorisation map $\operatorname{vec}|_{\mathrm{Diag}_1(B,A)}:\mathrm{Diag}_1(B,A)\to\ker P_{\mathrm{CZ}}$ is a linear isomorphism (88).
--
--   Differences from the source:
--   - encoding: "under fixed bases": $N_B^\vee$, $U_A$ with columns forming bases → every pair of matrices whose columns are linearly independent and span the respective kernel; reason: quantified over all choices, as in the paper
--   - encoding: $\operatorname{vec}$, Kronecker products → as in Theorem 3.1; reason: same coordinates
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Corollary B.4, p. 32

import Mathlib
import Definitions.hex_ee.hex_80.Def_ChainMapGadgets_Vectorisation

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Corollary B.4** (arXiv:2607.02482v1, Corollary B.4, p. 32). Under fixed bases and the
vectorisation convention, the restricted vectorisation map
`vec|_{Diag₁(B,A)} : Diag₁(B, A) ≅ ker P_CZ` (88) is a linear isomorphism, where
`P_CZ = [[(N^∨_B)ᵀ ⊗ ∂₁^A], [∂₁^B ⊗ U_Aᵀ]]` (87), `N^∨_B` is a matrix whose columns form a basis of
`ker (∂₂^B)ᵀ` and `U_A` a matrix whose columns form a basis of `ker((∂₂^A)ᵀ)` (p. 32).

Stated for every such pair of basis matrices: there is an `𝔽₂`-linear equivalence from
`Diag₁(B, A)` onto `ker P_CZ` whose underlying function is `vec` (column-stacking). -/
theorem corollary_B_4 (A B : CSSCode) {kN kU : ℕ} (NvB : Matrix (Fin B.n) (Fin kN) (ZMod 2))
    (UA : Matrix (Fin A.n) (Fin kU) (ZMod 2))
    (hNvB : IsColumnBasis (LinearMap.ker (mulVecLin (B.HZᵀ)ᵀ)) NvB)
    (hUA : IsColumnBasis (LinearMap.ker (mulVecLin (A.HZᵀ)ᵀ)) UA) :
    ∃ e : Diag1 B A ≃ₗ[ZMod 2] LinearMap.ker (mulVecLin (matPCZ B A NvB UA)),
      ∀ ζ1 : Diag1 B A,
        (e ζ1 : Fin B.n × Fin A.n → ZMod 2) = vec (ζ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) := by sorry

end ChainMapGadgets
