-- Prove2me | Theorems.hex_30.hex_e7.Thm_DepthOneCSS_seed_support
-- name    : DepthOneCSS.seed_support
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:20.215751+00:00
-- url     : https://prove2.me/theorems/30e7da15-1a9c-5733-a56e-e730a60072bd
-- title:
--   Seed-support bounds — $d_X\ge d_X(S)$ for disjoint sets, $d_X\ge\lceil d_X(S)/\kappa\rceil$, and $d_X\le d_X(S)$ without a twist
-- statement:
--   Let $S$ be a positive CSS code and $K$ a kernel without logical qubits, with any $M$, $N$. The seed support of a nontrivial X logical $X(v)$ of $Q$ — the seed qubits whose sets $F_i$ meet $v$ an odd number of times — is a nontrivial seed X logical. Hence, if the sets $F_i$ are disjoint, $d_X(Q)\ge d_X(S)$; if every kernel qubit lies in at most $k\ge1$ sets, $d_X(Q)\ge\lceil d_X(S)/k\rceil$. Without a twist ($N=0$), for every $M$ and every kernel $K'$ (also one with logical qubits), $d_X\le d_X(S)$.
--
--   Differences from the source:
--   - encoding: positive CSS code CSS(S_X, S_Z) with commuting stabilizers → CSSCode (a pair of subspaces of 𝔽₂^qubits) with the hypothesis IsValid (S_X ⊆ S_Z^⊥); qubits are arbitrary finite types (seed σ, kernel κ, coupled code σ ⊕ κ); reason: standing assumption of Sec. IV A; labels 1..m, q are a naming choice
--   - encoding: distances d_X, d_Z, d, d_part are minima, ∞ for a code without logical operators (Appendix A 4) → ℕ∞-valued infima, ⊤ for an empty set; reason: Lean convention; the paper's ∞, same values on every instance
--   - encoding: d_X ≥ ⌈d_X(S)/κ⌉ for κ the largest number of sets containing a kernel qubit → d_X(S) ≤ k · d_X for every k > 0 bounding the number of sets containing each kernel qubit; reason: equivalent in ℕ∞ for k ≥ 1; ⌈·/0⌉ is undefined, and k = 0 forces M = 0 where k = 1 applies
-- source:
--   arXiv:2610.06730v1, Seed-support bounds (Section IV B, PDF 7), p. 7

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Seed-support bounds (Sec. IV B, p. 7; Appendix A 2, p. 15). For a kernel without logical
qubits and any twist, the seed support of a nontrivial X logical `X(v)` of `Q` (the seed qubits
whose sets meet `v` an odd number of times) is a nontrivial seed X logical; if the sets `F_i` are
disjoint then `d_X ≥ d_X(S)`; if every kernel qubit lies in at most `k` sets then
`d_X ≥ ⌈d_X(S)/k⌉`, i.e. `d_X(S) ≤ k d_X`. Without a twist (`N = 0`), for every `M` and every
kernel (also one with logical qubits), `d_X ≤ d_X(S)`. -/
theorem seed_support {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK0 : K.IsStabilizerState)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (∀ v ∈ (coupledCode S K M N).LX, parities M v ∈ S.LX) ∧
    (SetsDisjoint M → S.dX ≤ (coupledCode S K M N).dX) ∧
    (∀ k : ℕ, 0 < k → (∀ q, setsContaining M q ≤ k) →
      S.dX ≤ (k : ℕ∞) * (coupledCode S K M N).dX) ∧
    (∀ K' : CSSCode κ, K'.IsValid → (coupledCode S K' M 0).dX ≤ S.dX) := by sorry

end DepthOneCSS
