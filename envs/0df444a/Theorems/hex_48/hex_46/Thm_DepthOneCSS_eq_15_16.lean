-- Prove2me | Theorems.hex_48.hex_46.Thm_DepthOneCSS_eq_15_16
-- name    : DepthOneCSS.eq_15_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:07.576904+00:00
-- url     : https://prove2.me/theorems/48467a17-2276-52ed-a700-3a6101138f69
-- title:
--   Eqs. (15)-(16) — seed Z logicals map to $\prod_{i\in z}Z(F_i)$, so $d_Z\le\min_z\sum_{i\in z}|F_i|\le \ell\, d_Z(S)$
-- statement:
--   For positive CSS codes $S$, $K$ and any $M$, $N$ (any twist and kernel), with $F_i=\{i\}\cup\{q:M_{iq}=1\}$:
--
--   1. $\sum_i z_i\mathbf 1_{F_i}$ is the support of $\prod_{i\in z}Z(F_i)$, and for every nontrivial seed Z logical $Z(z)$, $WZ(z)W^\dagger=\prod_{i\in z}Z(F_i)$ (Eq. (15)).
--   2. This operator is a nontrivial Z logical of $Q$, supported in $\bigcup_{i\in z}F_i$; a kernel qubit $q$ lies in its support exactly when it lies in an odd number of the sets $F_i$, $i\in z$ (a qubit in an even number drops out).
--   3. $d_Z(Q)\le\min_{Z(z)\in L_Z(S)}\sum_{i\in z}|F_i|$, and this minimum is at most $\ell\,d_Z(S)$ for every $\ell\ge1$ with $|F_i|\le\ell$ for all $i$ (Eq. (16)).
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: ℓ is any bound with |F_i| ≤ ℓ → any ℓ with 0 < ℓ and |F_i| ≤ ℓ; reason: |F_i| ≥ 1, so every bound is ≥ 1 when m ≥ 1; 0 < ℓ only excludes the empty seed with ℓ = 0, where ℕ∞ gives 0·∞ = 0
--   - encoding: ∏_{i∈z} Z(F_i); 'a kernel qubit in an even number of them drops out' → Z(zImage M z) with zImage M z = ∑_i z_i 1_{F_i}; the kernel coordinate is nonzero iff an odd number of the F_i (i ∈ z) contain q; reason: products of Z operators add supports mod 2
-- source:
--   arXiv:2610.06730v1, Eqs. (15)-(16) (Section IV B, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Eqs. (15)-(16) (Sec. IV B, p. 7). For any twist and kernel, every nontrivial seed Z logical
`Z(z)` is carried to `W Z(z) W† = ∏_{i ∈ z} Z(F_i)` (support `∑_{i ∈ z} 1_{F_i}`). This is a
nontrivial Z logical of `Q`, supported in the union of the sets `F_i` with `i ∈ z`, where a
kernel qubit lying in an even number of them drops out. Therefore
`d_Z ≤ min_{Z(z) ∈ L_Z(S)} ∑_{i ∈ z} |F_i| ≤ ℓ d_Z(S)` for every bound `ℓ ≥ 1` on the `|F_i|`. -/
theorem eq_15_16 {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ z : BVec σ, zImage M z = ∑ i, z i • ind (setF M i)) ∧
    (∀ z ∈ S.LZ, opW M N * pauliZ (inlVec z : BVec (σ ⊕ κ)) * (opW M N)ᴴ = pauliZ (zImage M z)) ∧
    (∀ z ∈ S.LZ, zImage M z ∈ (coupledCode S K M N).LZ ∧
      (∀ x, zImage M z x ≠ 0 → ∃ i, z i ≠ 0 ∧ x ∈ setF M i) ∧
      (∀ q : κ, zImage M z (Sum.inr q) ≠ 0 ↔ Odd (univ.filter fun i => z i ≠ 0 ∧ M i q = 1).card)) ∧
    (coupledCode S K M N).dZ ≤ ⨅ z ∈ S.LZ, ((∑ i ∈ supp z, setFCard M i : ℕ) : ℕ∞) ∧
    ∀ ℓ : ℕ, 0 < ℓ → (∀ i, setFCard M i ≤ ℓ) →
      (⨅ z ∈ S.LZ, ((∑ i ∈ supp z, setFCard M i : ℕ) : ℕ∞)) ≤ (ℓ : ℕ∞) * S.dZ := by sorry

end DepthOneCSS
