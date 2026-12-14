-- Prove2me | Theorems.hex_2f.hex_33.Thm_ChainMapGadgets_eq_92
-- name    : ChainMapGadgets.eq_92
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:29:51.590429+00:00
-- url     : https://prove2.me/theorems/2f3386b0-5fda-5ba2-8208-3647e94be828
-- title:
--   Appendix B.3, Eq. (92) — $\Gamma_{AB}$ is linear and every logically targeted diagonal family is empty or affine
-- statement:
--   Let $A$, $B$ be CSS codes and $L_X^A\in\mathbb F_2^{k_A\times n_A}$, $L_X^B\in\mathbb F_2^{k_B\times n_B}$ matrices whose rows represent bases of $H^1(A)$, $H^1(B)$. Then (a) $\Gamma_{AB}(\zeta_1)=L_X^A\zeta_1(L_X^B)^{\mathsf T}$ (89) is linear on $\mathrm{Diag}_1(B,A)$; (b) for every linear $\mathcal T_{\mathrm{CZ}}:\mathbb F_2^{k_A\times k_B}\to\mathbb F_2^t$ and $b\in\mathbb F_2^t$, the logically targeted diagonal family $\mathrm{Diag}_1(B,A)|_{(\mathcal T_{\mathrm{CZ}},b)}=\{\zeta_1\in\mathrm{Diag}_1(B,A)\mid\mathcal T_{\mathrm{CZ}}(\Gamma_{AB}(\zeta_1))=b\}$ (92) is either empty or an affine subspace of $\mathrm{Diag}_1(B,A)$: for each of its elements $\zeta_1^{(0)}$ it equals $\zeta_1^{(0)}+\{\delta\in\mathrm{Diag}_1(B,A)\mid\mathcal T_{\mathrm{CZ}}(\Gamma_{AB}(\delta))=0\}$.
--
--   Differences from the source:
--   - encoding: "affine subspace of $\mathrm{Diag}_1(B,A)$" → the set equals $\zeta_1^{(0)}+\ker(\mathcal T_{\mathrm{CZ}}\circ\Gamma_{AB}|_{\mathrm{Diag}_1})$ for each of its elements $\zeta_1^{(0)}$; reason: a nonempty coset of a subspace is exactly an affine subspace with that direction
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Appendix B.3, Eq. (92) (logically targeted diagonal family is affine), p. 32

import Mathlib
import Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Appendix B.3, Eq. (92)** (arXiv:2607.02482v1, Appendix B.3, Eqs. (89)-(92), p. 32).
With `L_X^A ∈ 𝔽₂^{k_A × n_A}`, `L_X^B ∈ 𝔽₂^{k_B × n_B}` whose rows are representatives of bases of
`H¹(A)`, `H¹(B)`, the logical CZ matrix `Γ_AB(ζ₁) := L_X^A ζ₁ (L_X^B)ᵀ` (89) depends linearly on
`ζ₁ ∈ Diag₁(B, A)`; for every linear `𝒯_CZ : 𝔽₂^{k_A × k_B} → 𝔽₂^t` (91) and `b ∈ 𝔽₂^t`, the
logically targeted diagonal family
`Diag₁(B, A)|_(𝒯_CZ, b) := {ζ₁ ∈ Diag₁(B, A) | 𝒯_CZ(Γ_AB(ζ₁)) = b}` (92) is either empty or an
affine subspace of `Diag₁(B, A)`: for each of its elements `ζ₁⁽⁰⁾` it equals
`ζ₁⁽⁰⁾ + {δ ∈ Diag₁(B, A) | 𝒯_CZ(Γ_AB(δ)) = 0}`. -/
theorem eq_92 (A B : CSSCode) {kA kB : ℕ}
    (LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (hLXA : IsXLogicalBasis A LXA) (hLXB : IsXLogicalBasis B LXB) :
    (∀ ζ ∈ Diag1 B A, ∀ ζ' ∈ Diag1 B A,
        GammaAB LXA LXB (ζ + ζ') = GammaAB LXA LXB ζ + GammaAB LXA LXB ζ') ∧
      (∀ (c : ZMod 2), ∀ ζ ∈ Diag1 B A, GammaAB LXA LXB (c • ζ) = c • GammaAB LXA LXB ζ) ∧
      ∀ {t : ℕ} (TCZ : Matrix (Fin kA) (Fin kB) (ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2))
        (b : Fin t → ZMod 2),
        targetedDiagFamily B A LXA LXB TCZ b = ∅ ∨
          ∀ ζ0 ∈ targetedDiagFamily B A LXA LXB TCZ b,
            targetedDiagFamily B A LXA LXB TCZ b =
              (fun δ => ζ0 + δ) '' {δ | δ ∈ Diag1 B A ∧ TCZ (GammaAB LXA LXB δ) = 0} := by sorry

end ChainMapGadgets
