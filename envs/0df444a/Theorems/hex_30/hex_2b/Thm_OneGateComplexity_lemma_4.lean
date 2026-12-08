-- Prove2me | Theorems.hex_30.hex_2b.Thm_OneGateComplexity_lemma_4
-- name    : OneGateComplexity.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:07.439282+00:00
-- url     : https://prove2.me/theorems/302b5030-0a0e-5802-8a22-a08effd7d69d
-- title:
--   Lemma 4 — mixing: $\mathbb E[\mathrm{Ad}_{U_m}A\,\mathrm{Ad}_{U_m}^{-1}]\preceq(2\operatorname{Tr}A/D)I$ for $m=C_{\mathrm{mix}}n^2$
-- statement:
--   There is an absolute constant $C_{\mathrm{mix}}$ such that for every $n$, with $m=C_{\mathrm{mix}}n^2$ and $U_m$ the all-to-all 2-local random unitary of $m$ gates,
--   $$\mathbb E\big[\mathrm{Ad}_{U_m}A\,\mathrm{Ad}_{U_m}^{-1}\big]\preceq\frac{2\operatorname{Tr}A}{D}I_{\mathfrak g_n}\qquad(4.10)$$
--   for every deterministic positive semidefinite operator $A$ on $\mathfrak g_n$ (`MixingBound C_mix`).
--
--   Differences from the source:
--   - reading: an absolute constant C_mix with m = C_mix n² gates → ∃ C_mix : ℕ; reason: m = C_mix n² is a number of gates; a natural C_mix exists whenever a real one does (the proof allows any large C_mix), and the Lean claim implies the source's
--   - encoding: operators on the real Hilbert space g_n, Loewner order ⪯, |X⟩⟨X|, I_{g_n}, Tr → real D×D matrices GOp n in the orthonormal Pauli basis p°_n of g_n; A ⪯ B as (B − A).PosSemidef; |X⟩⟨X| = vecMulVec (coord X) (coord X); I = 1; Tr = Matrix.trace; reason: eq. (2.1): p°_n is an orthonormal basis of g_n, so the coordinate map is an isometry; same instances
--   - encoding: E of an operator-valued random variable → entrywise Bochner integral (expectOp); reason: the integrand is continuous and bounded on a compact space, hence integrable; same value
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 4, p. 14

import Mathlib
import Definitions.hex_5a.hex_c6.Def_OneGateComplexity_Selector

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 4 (arXiv:2609.17457v1, p. 14). There is an absolute constant `C_mix` such that, for
`m = C_mix n²` and the all-to-all 2-local random unitary `U_m` of `m` gates,
`E[Ad_{U_m} A Ad_{U_m}^{−1}] ⪯ (2 Tr A / D) I_{g_n}` (4.10) for every deterministic positive
semidefinite operator `A` on `g_n` (`MixingBound C_mix`, for every `n`). -/
theorem lemma_4 : ∃ Cmix : ℕ, MixingBound Cmix := by sorry

end OneGateComplexity
