-- Prove2me | Theorems.hex_22.hex_a8.Thm_QCapNoEncoding_lemma_1
-- name    : QCapNoEncoding.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:40.647262+00:00
-- url     : https://prove2.me/theorems/22a8d2a4-da0e-564f-a5c9-2cbe0695645e
-- title:
--   Lemma 1 — $|S(\mathrm{Tr}_A|\psi\rangle\langle\psi|)-S(\mathrm{Tr}_A|\varphi\rangle\langle\varphi|)|\le2\sqrt\epsilon\log d+1$ for $|\langle\psi|\varphi\rangle|^2\ge1-\epsilon$, $\epsilon<1/36$
-- statement:
--   Let $|\psi\rangle,|\varphi\rangle$ be unit vectors in $H=H_A\otimes H_B$ (finite-dimensional) with $|\langle\psi|\varphi\rangle|^2\ge1-\epsilon$, where $\epsilon<\frac1{36}$. Then
--   $$\big|S(\operatorname{Tr}_A|\psi\rangle\langle\psi|)-S(\operatorname{Tr}_A|\varphi\rangle\langle\varphi|)\big|\le2\sqrt\epsilon\,\log_2d+1,$$
--   where $d=\dim H_B$ and $S$ is the von Neumann entropy in bits.
--
--   Differences from the source:
--   - reading: log (base not written in the displayed bound) → Real.logb 2 (log base 2); reason: the paper works in bits throughout: H2 is written with log2 (p. 3) and the erasure capacity 1 - 2p is in qubits
--   - encoding: finite-dimensional Hilbert spaces → finite index types α, β, vectors as functions to C and operators as matrices; reason: Lean convention; an empty type makes the hypotheses unsatisfiable (no unit vector or density operator exists), so no instance is added or lost
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Lemma 1, p. 6

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Lemma 1 (p. 6): for unit vectors `ψ, φ` in a bipartite space `H_A ⊗ H_B = ℂ^(α × β)` with
`|⟨ψ|φ⟩|² ≥ 1 − ε` and `ε < 1/36`,
`|S(Tr_A |ψ⟩⟨ψ|) − S(Tr_A |φ⟩⟨φ|)| ≤ 2 √ε log₂ d + 1`, where `d = dim H_B` and `S` is the von
Neumann entropy in bits. -/
theorem lemma_1 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ψ φ : α × β → ℂ) (hψ : IsUnitVec ψ) (hφ : IsUnitVec φ) (ε : ℝ)
    (hov : 1 - ε ≤ overlapSq ψ φ) (hε : ε < 1 / 36) :
    |entropy (ptraceLeft (proj ψ)) - entropy (ptraceLeft (proj φ))| ≤
      2 * Real.sqrt ε * Real.logb 2 (Fintype.card β) + 1 := by sorry

end QCapNoEncoding
