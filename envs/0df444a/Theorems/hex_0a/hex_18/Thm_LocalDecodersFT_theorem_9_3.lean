-- Prove2me | Theorems.hex_0a.hex_18.Thm_LocalDecodersFT_theorem_9_3
-- name    : LocalDecodersFT.theorem_9_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:49.802487+00:00
-- url     : https://prove2.me/theorems/0a18a054-eb9e-5752-8f9d-43df28bd3933
-- title:
--   Theorem 9.3 — the parallelized division process eliminates a syndrome in $O(W)$ rounds within an $O(W)$ box
-- statement:
--   Fix a translation-invariant code on $\mathbb Z^D$ with excitation map $\varepsilon:R^{2q}\to R^m$. Fix weight-order data: positive $\omega_i$ with $\{1,\omega_1,\dots,\omega_D\}$ linearly independent over $\mathbb Q$, and distinct positive integers $\eta_a$. Let $G=\{g_1,\dots,g_s\}$ be a Gröbner basis of $\varepsilon^+$ for the induced order, let $h_j$ satisfy $\varepsilon h_j=g_j$, and fix a priority ordering. Let $f\in\operatorname{im}\varepsilon$ be a syndrome supported in a box of side length at most $W$ whose coordinatewise-minimal corner is the origin. Then the parallelized division process eliminates $f$ in $O(W)$ rounds. Throughout the process, the syndrome and the accumulated correction are supported in a box of side length $O(W)$.
--
--   The constant depends only on the code, the weight data, $G$, the $h_j$ and the priority order. The theorem gives a local, linear-time neutralization step for general translation-invariant codes.
--
--   Differences from the source:
--   - reading: O(W) → ≤ C (W + 1) with C depending only on ε, ω, η, G, H and the priority order; reason: W = 0 (a single-cell box) still needs a round; the proof gives ⌈Φ_max(0)/δ⌉ ≤ ⌈((Σω_i)W + max η_a)/δ⌉
--   - generalization: the excitation map of a translation-invariant Pauli stabilizer code → any 𝔽₂-linear translation-commuting map ε : R^n → R^m; reason: the proof uses only the Gröbner property of ε⁺; excitation maps are such maps
--   - generalization: the syndrome is supported in a box of side O(W) → the syndrome is supported in the origin-anchored box {0, …, C(W+1)}^D; reason: a stronger conclusion; the proof shows 0 ≤ v_i ≤ Φ_max(0)/ω_i
--   - encoding: an arbitrary priority ordering of G → the index order of Fin s; reason: every ordering is the index order after relabelling G and H
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 9.3, p. 108

import Mathlib
import Definitions.hex_b4.hex_fb.Def_LocalDecodersFT_Groebner

namespace LocalDecodersFT

/-- Theorem 9.3 (arXiv:2609.11457v2, p. 108). Fix a translation-invariant code on `ℤ^D` through its
excitation map `ε : R^n → R^m` (here any `R`-linear map; for a stabilizer code with `q` qubits
per cell, `n = 2q`), weight-order data `ω, η` (positive `ω_i` with `{1, ω_1, …, ω_D}` linearly
independent over `ℚ`, distinct positive integers `η_a`), a Gröbner basis `G = {g_1, …, g_s}` of
`ε⁺ = im ε ∩ S^m` for the induced weight order with leading terms `LT(g_j) = x^{a_j} e_{b_j}`,
finitely supported Pauli operators `h_j` with `ε h_j = g_j`, and the priority ordering given by
the index order of `Fin s`. Then there is a constant `C` such that for every `W` and every
syndrome `f ∈ im ε` supported in the box `{0, …, W}^D` (coordinatewise-minimal corner at the
origin), the parallelized division process eliminates `f` within `C (W + 1)` rounds, and at every
round the syndrome is supported in the box `{0, …, C (W + 1)}^D` and the accumulated correction
in some box of side length at most `C (W + 1)`. -/
theorem theorem_9_3 {D n m s : ℕ} (ε : TIMap D n m) (ω : Fin D → ℝ) (η : Fin m → ℕ)
    (hωη : IsWeightOrderData ω η) (g : Fin s → LMod D m) (lt : Fin s → ModMon D m)
    (hG : IsGroebnerBasis ε ω η g lt) (h : Fin s → LMod D n) (hh : ∀ j, ε.toFun (h j) = g j) :
    ∃ C : ℕ, ∀ (W : ℕ) (f : LMod D m), f ∈ Set.range ε.toFun →
      (∀ ua ∈ f.support, ∀ i, 0 ≤ ua.1 i ∧ ua.1 i ≤ W) →
      (∀ t, C * (W + 1) ≤ t → (divisionProcess ε lt h f t).1 = 0) ∧
      (∀ t, ∀ ua ∈ (divisionProcess ε lt h f t).1.support, ∀ i,
        0 ≤ ua.1 i ∧ ua.1 i ≤ (C * (W + 1) : ℕ)) ∧
      ∀ t, ∃ corner : Fin D → ℤ, ∀ ua ∈ (divisionProcess ε lt h f t).2.support, ∀ i,
        corner i ≤ ua.1 i ∧ ua.1 i ≤ corner i + (C * (W + 1) : ℕ) := by sorry

end LocalDecodersFT
