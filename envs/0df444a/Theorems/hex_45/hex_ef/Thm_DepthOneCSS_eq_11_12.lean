-- Prove2me | Theorems.hex_45.hex_ef.Thm_DepthOneCSS_eq_11_12
-- name    : DepthOneCSS.eq_11_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:18.253214+00:00
-- url     : https://prove2.me/theorems/45ef887e-8db0-597e-af25-ef3177275f13
-- title:
--   Eqs. (11)-(13) — the coupled code is CSS with $k_S+k_K$ logical qubits, distance minima over images, and the binary form $E$, $E^{-T}$
-- statement:
--   For positive CSS codes $S$, $K$ and any $M$, $N$, let $Q$ be the CSS code with $Q_X=E(S_X\oplus K_X)$, $Q_Z=E^{-T}(S_Z\oplus K_Z)$, $E=\begin{pmatrix}I+MN&M\\N&I\end{pmatrix}$, $E^{-T}=\begin{pmatrix}I&N^T\\M^T&I+M^TN^T\end{pmatrix}$ (Appendix A 1). Then: $Q$ is a valid CSS code whose code space is $W(S\otimes K)$; it encodes $k_S+k_K$ logical qubits; its nontrivial X and Z logicals are the images under $E$, $E^{-T}$ of those of $S\otimes K$, so $d_X=\min_{P\in L_X(S\otimes K)}\mathrm{wt}(WPW^\dagger)$ (Eq. (11)) and $d_Z=\min_{P\in L_Z(S\otimes K)}\mathrm{wt}(WPW^\dagger)$ (Eq. (12)); the least weight of a nontrivial logical with both X and Z parts allowed is $d=\min(d_X,d_Z)$; for every partition $B$, $d_{\mathrm{part}}(Q;B)$ is the same pair of minima with the weight replaced by the number of parts met. In binary form $WX(v)W^\dagger=X(Ev)$, $WZ(v)W^\dagger=Z(E^{-T}v)$, $(E^{-T})^TE=I$, $E(a,u)=(a+M(Na+u),Na+u)$ and $E^{-T}(z,y)=(z+N^Ty,M^T(z+N^Ty)+y)$ (Eq. (A1)); at $N=0$, $Q_X=\{(g+Mb,b)\}$ and $Q_Z=\{(z,M^Tz+y)\}$ with $g\in S_X$, $b\in K_X$, $z\in S_Z$, $y\in K_Z$ (Eq. (A2)).
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: W = U_M V_N, products of CNOTs → basis permutations (s,u) ↦ (s + Mu, u) and (s,u) ↦ (s, u + Ns), W = U_M V_N with V_N applied first; reason: each circuit is a product of commuting CNOTs, whose product acts exactly so on basis states
--   - encoding: the coupled code Q = W(S ⊗ K) → coupledCode S K M N with Q_X = E(S_X ⊕ K_X), Q_Z = E^{-T}(S_Z ⊕ K_Z) (Appendix A 1), code space coupledSpace = W·codeSpace(S ⊗ K); reason: the binary form of Appendix A 1; Eqs. (11)-(13) (milestone eq_11_12) state that it is W(S ⊗ K)
--   - encoding: a partition B of the qubits → a part-label function B : qubits → β (parts = fibres); reason: every partition is the fibre partition of its label map
--   - reading: 'd = min(d_X, d_Z), because a logical operator with both X and Z parts has a nontrivial pure X or pure Z component on no larger support' → mixedDist Q (least support of a nontrivial mixed logical) = dist Q = min(d_X, d_Z); reason: the sentence asserts that mixed logicals do not lower the distance
-- source:
--   arXiv:2610.06730v1, Eqs. (11)-(13) (Section IV B, PDF 6), p. 6

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eqs. (11)-(13) (Sec. IV B, p. 6) and Eqs. (A1)-(A2) (Appendix A 1, p. 15). For CSS codes
`S` (seed) and `K` (kernel) and any `M`, `N`, the code `Q = W(S ⊗ K)`:
* is the CSS code with check spaces `Q_X = E(S_X ⊕ K_X)`, `Q_Z = E^{-T}(S_Z ⊕ K_Z)` (its code space
  is `W` applied to the code space of `S ⊗ K`), and encodes `k_S + k_K` logical qubits;
* its nontrivial logicals are the images of those of `S ⊗ K`, so
  `d_X = min_{P ∈ L_X(S⊗K)} wt(W P W†)`, `d_Z = min_{P ∈ L_Z(S⊗K)} wt(W P W†)`, and the minimum
  weight over all (mixed) logicals is `d = min(d_X, d_Z)`; with parts of any partition counted
  instead of qubits these minima give the partition distance;
* in binary form `W X(v) W† = X(E v)` and `W Z(v) W† = Z(E^{-T} v)` with `E = [[I+MN, M],[N, I]]`,
  `E^{-T}` the inverse transpose, `E(a,u) = (a + M(Na+u), Na+u)`,
  `E^{-T}(z,y) = (z + Nᵀy, Mᵀ(z + Nᵀy) + y)`;
* at `N = 0`, `Q_X = {(g + Mb, b)}` and `Q_Z = {(z, Mᵀz + y)}` with `g ∈ S_X`, `b ∈ K_X`, `z ∈ S_Z`,
  `y ∈ K_Z`. -/
theorem eq_11_12 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K M N).IsValid ∧
    codeSpace (coupledCode S K M N) = coupledSpace S K M N ∧
    (coupledCode S K M N).numLogical = S.numLogical + K.numLogical ∧
    (coupledCode S K M N).LX = (fun v => matE M N *ᵥ v) '' (S.prod K).LX ∧
    (coupledCode S K M N).LZ = (fun v => matEinvT M N *ᵥ v) '' (S.prod K).LZ ∧
    (coupledCode S K M N).dX = ⨅ v ∈ (S.prod K).LX, (wt (matE M N *ᵥ v) : ℕ∞) ∧
    (coupledCode S K M N).dZ = ⨅ v ∈ (S.prod K).LZ, (wt (matEinvT M N *ᵥ v) : ℕ∞) ∧
    (coupledCode S K M N).mixedDist = (coupledCode S K M N).dist ∧
    (∀ (β : Type) [DecidableEq β] (B : σ ⊕ κ → β),
      (coupledCode S K M N).partDist B =
        min (⨅ v ∈ (S.prod K).LX, (CSSCode.partsMet B (supp (matE M N *ᵥ v)) : ℕ∞))
          (⨅ v ∈ (S.prod K).LZ, (CSSCode.partsMet B (supp (matEinvT M N *ᵥ v)) : ℕ∞))) ∧
    (∀ v : BVec (σ ⊕ κ), opW M N * pauliX v * (opW M N)ᴴ = pauliX (matE M N *ᵥ v)) ∧
    (∀ v : BVec (σ ⊕ κ), opW M N * pauliZ v * (opW M N)ᴴ = pauliZ (matEinvT M N *ᵥ v)) ∧
    (matEinvT M N)ᵀ * matE M N = 1 ∧
    (∀ (a : BVec σ) (u : BVec κ),
      matE M N *ᵥ joinVec a u = joinVec (a + M *ᵥ (N *ᵥ a + u)) (N *ᵥ a + u)) ∧
    (∀ (z : BVec σ) (y : BVec κ),
      matEinvT M N *ᵥ joinVec z y = joinVec (z + Nᵀ *ᵥ y) (Mᵀ *ᵥ (z + Nᵀ *ᵥ y) + y)) ∧
    (∀ v : BVec (σ ⊕ κ), v ∈ (coupledCode S K M 0).SX ↔
      ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = joinVec (g + M *ᵥ b) b) ∧
    (∀ v : BVec (σ ⊕ κ), v ∈ (coupledCode S K M 0).SZ ↔
      ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = joinVec z (Mᵀ *ᵥ z + y)) := by sorry

end DepthOneCSS
