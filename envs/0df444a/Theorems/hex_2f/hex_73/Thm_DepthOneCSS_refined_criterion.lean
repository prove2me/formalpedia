-- Prove2me | Theorems.hex_2f.hex_73.Thm_DepthOneCSS_refined_criterion
-- name    : DepthOneCSS.refined_criterion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:25.785066+00:00
-- url     : https://prove2.me/theorems/2f738100-3e6c-5dae-b944-e69e83a4b5ef
-- title:
--   Refined kernel criterion — the layer preserves $Q$ iff $\prod_{j\in A}iX(L'_j)$ is an X stabilizer for every Z stabilizer
-- statement:
--   In the setting of Eq. (21): for a Z stabilizer $Z(b)$ of $Q$ let $A$ be the set of rotations $X(L'_j)$ anticommuting with it. Conjugation by the layer maps $Z(b)$ to $Z(b)\prod_{j\in A}(iX(L'_j))$. The layer preserves $Q$ exactly when, for every Z stabilizer, $\prod_{j\in A}iX(L'_j)$ is an X stabilizer of $Q$ with its phase ($=X(g)$, $g\in Q_X$). It suffices to check the kernel checks $WZ(y)W^\dagger$, $y\in K_Z$. Preservation fixes the logical action, the same as for the all-plus kernel.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - reading: 'conjugation by the layer maps the stabilizer to itself times ∏_{j∈A} ±iX(L'_j), with the sign of each rotation' → factor +i X(L'_j) for every j ∈ A; reason: every rotation of the layer is √X(L) = e^{-iπX(L)/4}, whose conjugation gives Z ↦ Z·(iX(L)) on an anticommuting Z
-- source:
--   arXiv:2610.06730v1, Refined kernel criterion (Appendix A 6, PDF 18), p. 18

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Refined kernel criterion (Appendix A 6, p. 18). Setting of Eq. (21): a kernel without logical
qubits and a layer `∏_j √X(L'_j)` implementing the seed logical gate `U` for the all-plus kernel.
For a Z stabilizer `Z(b)` of `Q`, let `A` be the set of rotation generators `X(L'_j)` anticommuting
with it. Conjugation by the layer maps it to `Z(b) ∏_{j ∈ A} (i X(L'_j))`. The layer preserves `Q`
exactly when this product is an X stabilizer of `Q`, phase included, for every Z stabilizer; it
suffices to check the kernel checks `W Z(y) W†`; and preservation fixes the logical action (the
same as for the all-plus kernel). -/
theorem refined_criterion {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) {n : ℕ} (L : Fin n → Finset (σ ⊕ κ))
    (U : Op σ) (hU : PreservesCode S U)
    (hplus : ∀ ψ ∈ codeSpace S,
      (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ plusState) =
        opW M N *ᵥ tensorVec (U *ᵥ ψ) plusState) :
    (∀ b : BVec (σ ⊕ κ),
      (List.ofFn fun j => sqrtXParity (L j)).prod * pauliZ b *
          ((List.ofFn fun j => sqrtXParity (L j)).prod)ᴴ =
        pauliZ b * (((List.finRange n).filter fun j => b ⬝ᵥ ind (L j) = 1).map
          fun j => I • pauliX (ind (L j))).prod) ∧
    ((∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) ↔
      ∀ b ∈ (coupledCode S K M N).SZ, ∃ g ∈ (coupledCode S K M N).SX,
        (((List.finRange n).filter fun j => b ⬝ᵥ ind (L j) = 1).map
          fun j => I • pauliX (ind (L j))).prod = pauliX g) ∧
    ((∀ y ∈ K.SZ, ∃ g ∈ (coupledCode S K M N).SX,
        (((List.finRange n).filter fun j => matEinvT M N *ᵥ inrVec y ⬝ᵥ ind (L j) = 1).map
          fun j => I • pauliX (ind (L j))).prod = pauliX g) →
      ∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) ∧
    ((∀ ψ ∈ coupledSpace S K M N,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ ψ ∈ coupledSpace S K M N) →
      ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        (List.ofFn fun j => sqrtXParity (L j)).prod *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (U *ᵥ ψ) χ) := by sorry

end DepthOneCSS
