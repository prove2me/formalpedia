-- Prove2me | Theorems.hex_11.hex_f9.Thm_QCapNoEncoding_lemma_2
-- name    : QCapNoEncoding.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:45.441386+00:00
-- url     : https://prove2.me/theorems/11f9afcf-f714-55db-a157-717e2069fd07
-- title:
--   Lemma 2 — reduced entropies of $\rho$ with $\langle\varphi|\rho|\varphi\rangle\ge1-\epsilon$ are close to those of $\varphi$, (19)–(20)
-- statement:
--   Let $|\varphi\rangle$ be a unit vector and $\rho$ a density operator on $H=H_A\otimes H_B$ (finite-dimensional) with $\langle\varphi|\rho|\varphi\rangle\ge1-\epsilon$ and $\epsilon<\frac1{72}$. Then, with entropies in bits,
--   $$|S(\operatorname{Tr}_A|\varphi\rangle\langle\varphi|)-S(\operatorname{Tr}_A\rho)|\le2\sqrt{2\epsilon}\,\log_2\dim H_B+2\qquad(19),$$
--   $$|S(\operatorname{Tr}_B|\varphi\rangle\langle\varphi|)-S(\operatorname{Tr}_B\rho)|\le2\sqrt{2\epsilon}\,\log_2\dim H_A+2\qquad\text{((19) for system }B),$$
--   $$|S(\operatorname{Tr}_A\rho)-S(\operatorname{Tr}_B\rho)|\le4\sqrt{2\epsilon}\,\log_2\max\{\dim H_A,\dim H_B\}+4\qquad(20).$$
--
--   Differences from the source:
--   - reading: 'and similarly for system B' → the explicit clause |S(Tr_B |φ⟩⟨φ|) − S(Tr_B ρ)| ≤ 2√(2ε) log2 dim H_A + 2; reason: the roles of A and B exchanged in (19): tracing out B leaves a state on H_A, whose dimension replaces dim H_B
--   - reading: log (base not written in the displayed bound) → Real.logb 2 (log base 2); reason: the paper works in bits throughout: H2 is written with log2 (p. 3) and the erasure capacity 1 - 2p is in qubits
--   - encoding: finite-dimensional Hilbert spaces → finite index types α, β, vectors as functions to C and operators as matrices; reason: Lean convention; an empty type makes the hypotheses unsatisfiable (no unit vector or density operator exists), so no instance is added or lost
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Lemma 2, p. 7

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Lemma 2 (p. 7): for a unit vector `φ` and a density operator `ρ` on `H_A ⊗ H_B = ℂ^(α × β)`
with `⟨φ|ρ|φ⟩ ≥ 1 − ε` and `ε < 1/72` (entropies in bits):
(19) `|S(Tr_A |φ⟩⟨φ|) − S(Tr_A ρ)| ≤ 2 √(2ε) log₂ dim H_B + 2`;
(19, system B) `|S(Tr_B |φ⟩⟨φ|) − S(Tr_B ρ)| ≤ 2 √(2ε) log₂ dim H_A + 2`;
(20) `|S(Tr_A ρ) − S(Tr_B ρ)| ≤ 4 √(2ε) log₂ max{dim H_A, dim H_B} + 4`. -/
theorem lemma_2 {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : α × β → ℂ) (hφ : IsUnitVec φ) (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsDensity ρ)
    (ε : ℝ) (hfid : 1 - ε ≤ expect φ ρ) (hε : ε < 1 / 72) :
    |entropy (ptraceLeft (proj φ)) - entropy (ptraceLeft ρ)| ≤
        2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card β) + 2 ∧
      |entropy (ptraceRight (proj φ)) - entropy (ptraceRight ρ)| ≤
        2 * Real.sqrt (2 * ε) * Real.logb 2 (Fintype.card α) + 2 ∧
      |entropy (ptraceLeft ρ) - entropy (ptraceRight ρ)| ≤
        4 * Real.sqrt (2 * ε) * Real.logb 2 (max (Fintype.card α) (Fintype.card β)) + 4 := by sorry

end QCapNoEncoding
