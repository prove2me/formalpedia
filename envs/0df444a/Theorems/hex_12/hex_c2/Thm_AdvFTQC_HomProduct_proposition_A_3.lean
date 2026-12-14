-- Prove2me | Theorems.hex_12.hex_c2.Thm_AdvFTQC_HomProduct_proposition_A_3
-- name    : AdvFTQC.HomProduct.proposition_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T07:26:46.575714+00:00
-- url     : https://prove2.me/theorems/12c29ffc-7027-5347-98de-2589019fa7b9
-- title:
--   Proposition A.3 (corrected: parity-check shape) — single-sector Künneth formula $C_Z/C_X^\perp\cong\bigotimes_iC^i_Z/C^{i\perp}_X$ ([BH14])
-- statement:
--   Let $F=\mathbb F_q$ be a finite field of characteristic 2 and $u\in\mathbb N$. For $i\in[u]$ let $C^i=(\ker H^i_X,\ker H^i_Z)$ be a CSS non-subsystem code whose parity-check matrices $H^i_X,H^i_Z\in F^{R_i\times N_i}$ have full rank (Definition A.2). Let $C=(C_X,C_Z)$ be the single-sector homological product of $C^1,\dots,C^u$. Then $\bigotimes_ic_i\in C_Z$ whenever $c_i\in C^i_Z$ for all $i$, and there is a linear isomorphism
--   $$\bigotimes_{i\in[u]}C^i_Z/C^{i\perp}_X\ \xrightarrow{\ \sim\ }\ C_Z/C_X^\perp$$
--   which maps $\bigotimes_i(c_i+C^{i\perp}_X)$ to $\bigotimes_ic_i+C_X^\perp$ for all $(c_i\in C^i_Z)_{i\in[u]}$.
--
--   Differences from the source:
--   - correction: parity-check matrices $H^i_X,H^i_Z\in\mathbb F_q^{\ell_i\times n_i}$ of full rank "so that $\dim(C^i_X)=\ell_i=\dim(C^i_Z)$" (Definition A.2) → $H^i_X,H^i_Z\in F^{R_i\times N_i}$ with a shared finite row set $R_i$ and rank $|R_i|$; reason: a full-rank $\ell_i\times n_i$ matrix has kernel dimension $n_i-\ell_i$, so the printed shape and the dimension clause agree only when $n_i=2\ell_i$ (e.g. $\ell_i=1$, $n_i=3$: full-rank $1\times3$ matrices have 2-dimensional kernels); the intended shape is $(n_i-\ell_i)\times n_i$, which the shared row set covers; equal row counts are what $(H^i_X)^\top H^i_Z$ needs; no intended instance is excluded.
--   - encoding: $u\in\mathbb N$, index set $[u]$, lengths $n_i$ with coordinates $[n_i]$ → `Fin u` and finite coordinate types `N i`, product coordinates `∀ i, N i`; reason: relabelling; same instances.
--   - encoding: "$[[n_i,k_i]]_q$ codes" → $n_i=|N_i|$, and $k_i$ is not named; reason: $k_i$ is the dimension of $C^i$ and no hypothesis is placed on it; same instances.
--   - encoding: $\mathbb F_q$ of characteristic 2 → `[Field F] [Fintype F] [CharP F 2]`; reason: same fields.
--   - encoding: the quotients $C^i_Z/C^{i\perp}_X$ and $C_Z/C_X^\perp$ → Mathlib quotients of $C^i_Z$ and $C_Z$ by the intersections with $C^{i\perp}_X$, $C_X^\perp$; the tensor product → `PiTensorProduct`; the isomorphism → a linear equivalence from the tensor product to $C_Z/C_X^\perp$ (the paper's map $\mapsfrom$ in the same direction), together with the conjunct $\bigotimes_ic_i\in C_Z$ that makes $\bigotimes_ic_i+C_X^\perp$ meaningful; reason: $C^{i\perp}_X\subseteq C^i_Z$ and $C_X^\perp\subseteq C_Z$ hold for these codes, so the quotients are the paper's; same statement.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Proposition A.3 (quoted from [BH14]), pp. 129–130

import Mathlib
import Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
import Definitions.hex_4c.hex_61.Def_AdvFTQC_HomProduct_HomologicalProduct

namespace AdvFTQC.HomProduct

open scoped TensorProduct

/-- Proposition A.3 (single-sector Künneth formula [BH14]; arXiv:2608.16857v2, pp. 129–130).
Let `F = 𝔽_q` have characteristic 2 and, for `i ∈ [u]`, let `Cⁱ = (ker Hⁱ_X, ker Hⁱ_Z)` be a CSS
non-subsystem code with full-rank parity-check matrices. Let `C = (C_X, C_Z)` be their
single-sector homological product (Definition A.2). Then `⊗ᵢ cᵢ ∈ C_Z` for all `cᵢ ∈ Cⁱ_Z`, and
there is a linear isomorphism `⊗ᵢ (Cⁱ_Z / Cⁱ_X^⊥) ≅ C_Z / C_X^⊥` mapping
`⊗ᵢ (cᵢ + Cⁱ_X^⊥)` to `⊗ᵢ cᵢ + C_X^⊥`. -/
theorem proposition_A_3 {F : Type*} [Field F] [Fintype F] [CharP F 2] (u : ℕ)
    {N R : Fin u → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    [∀ i, Fintype (R i)]
    (HX : ∀ i, Matrix (R i) (N i) F) (HZ : ∀ i, Matrix (R i) (N i) F)
    (hH : ∀ i, IsHomProductFactor (HX i) (HZ i)) :
    (∀ c : ∀ i, N i → F, (∀ i, c i ∈ (parityCheckCode (HX i) (HZ i)).CZ) →
        AdvFTQC.Codes.tensorVec c ∈ (homologicalProduct HX HZ).CZ) ∧
      ∃ e : (⨂[F] i, (parityCheckCode (HX i) (HZ i)).LogicalZ) ≃ₗ[F]
          (homologicalProduct HX HZ).LogicalZ,
        ∀ (c : ∀ i, ↥(parityCheckCode (HX i) (HZ i)).CZ)
          (hc : AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)) ∈ (homologicalProduct HX HZ).CZ),
          e (⨂ₜ[F] i, Submodule.Quotient.mk (c i)) =
            Submodule.Quotient.mk ⟨AdvFTQC.Codes.tensorVec (fun i => (c i : N i → F)), hc⟩ := by sorry

end AdvFTQC.HomProduct
