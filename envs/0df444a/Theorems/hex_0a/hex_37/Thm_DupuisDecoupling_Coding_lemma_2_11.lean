-- Prove2me | Theorems.hex_0a.hex_37.Thm_DupuisDecoupling_Coding_lemma_2_11
-- name    : DupuisDecoupling.Coding.lemma_2_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:02.498934+00:00
-- url     : https://prove2.me/theorems/0a3708c1-caf5-5a7f-9fb7-83250115d9d7
-- title:
--   Lemma 2.11: $\mathrm{Tr}[N^\dagger M]=\mathrm{vec}(N)^\dagger\mathrm{vec}(M)$
-- statement:
--   For arbitrary operators $M^{A\to B}$ and $N^{A\to B}$,
--   $$\mathrm{Tr}[N^\dagger M]=\mathrm{vec}(N)^\dagger\,\mathrm{vec}(M).$$
--
--   Differences from the source: none.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.11, p. 30

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Lemma 2.11,
p. 30 (PDF 42).

"Lemma 2.11. Let M^{A→B} and N^{A→B} be arbitrary operators. Then, Tr[N†M] = vec(N)† vec(M)."
-/

open Matrix

namespace DupuisDecoupling.Coding

/-- **Lemma 2.11.** `Tr[N†M] = vec(N)† vec(M)` for operators `M, N : A → B`. -/
theorem lemma_2_11 {a b : Type} [Fintype a] [Fintype b] (M N : Matrix b a ℂ) :
    (Nᴴ * M).trace = star (vec N) ⬝ᵥ vec M := by sorry

end DupuisDecoupling.Coding
