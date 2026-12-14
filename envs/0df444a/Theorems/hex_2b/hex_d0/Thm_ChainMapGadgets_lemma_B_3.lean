-- Prove2me | Theorems.hex_2b.hex_d0.Thm_ChainMapGadgets_lemma_B_3
-- name    : ChainMapGadgets.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:28.482568+00:00
-- url     : https://prove2.me/theorems/2bd0260f-9751-54e4-82c0-1d58d4be0870
-- title:
--   Lemma B.3 — $\zeta_1\in\mathrm{Diag}_1(B,A)$ induces a well-defined bilinear pairing $H^1(A)\times H^1(B)\to\mathbb F_2$
-- statement:
--   Let $A$, $B$ be CSS codes and $\zeta_1\in\mathrm{Diag}_1(B,A)$. Then there is an $\mathbb F_2$-bilinear pairing $\zeta_\star:H^1(A)\times H^1(B)\to\mathbb F_2$, $H^1=\ker\partial_2^{\mathsf T}/\operatorname{im}\partial_1^{\mathsf T}$ (83), with $\zeta_\star([x_A],[x_B])=x_A^{\mathsf T}\zeta_1x_B$ for all $x_A\in\ker(\partial_2^A)^{\mathsf T}$, $x_B\in\ker(\partial_2^B)^{\mathsf T}$ (84).
--
--   Differences from the source:
--   - encoding: bilinear pairing $H^1(A)\times H^1(B)\to\mathbb F_2$ → a linear map $H^1(A)\to(H^1(B)\to\mathbb F_2)$ (curried bilinear map); $H^1$ as a quotient of the cocycle submodule; reason: the standard form of a bilinear map
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Lemma B.3, p. 31

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Lemma B.3** (arXiv:2607.02482v1, Lemma B.3, p. 31). Any `ζ₁ ∈ Diag₁(B, A)` induces a
well-defined bilinear pairing `ζ⋆ : H¹(A) × H¹(B) → 𝔽₂`, `([x_A], [x_B]) ↦ x_Aᵀ ζ₁ x_B` (84), where
`H¹ = ker(∂₂ᵀ) / im(∂₁ᵀ) = ker H_Z / im H_Xᵀ` (83).

Stated as the existence of an `𝔽₂`-bilinear map `H¹(A) →ₗ H¹(B) →ₗ 𝔽₂` taking
`([x_A], [x_B])` to `x_A ⬝ᵥ (ζ₁ x_B)` for all representatives. -/
theorem lemma_B_3 (A B : CSSCode) (ζ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2))
    (hζ1 : ζ1 ∈ Diag1 B A) :
    ∃ f : A.H1co →ₗ[ZMod 2] B.H1co →ₗ[ZMod 2] ZMod 2,
      ∀ (xA : Fin A.n → ZMod 2) (hA : xA ∈ A.cocycles) (xB : Fin B.n → ZMod 2)
        (hB : xB ∈ B.cocycles),
        f (Submodule.Quotient.mk ⟨xA, hA⟩) (Submodule.Quotient.mk ⟨xB, hB⟩) =
          xA ⬝ᵥ (ζ1 *ᵥ xB) := by sorry

end ChainMapGadgets
