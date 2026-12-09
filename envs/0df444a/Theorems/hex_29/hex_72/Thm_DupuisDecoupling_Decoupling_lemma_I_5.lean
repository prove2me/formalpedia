-- Prove2me | Theorems.hex_29.hex_72.Thm_DupuisDecoupling_Decoupling_lemma_I_5
-- name    : DupuisDecoupling.Decoupling.lemma_I_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:11.417941+00:00
-- url     : https://prove2.me/theorems/29728d00-e849-530e-8b13-3a179e618c7c
-- title:
--   Lemma I.5 — $\|NM\|_2\le\|N\|_2\|M\|_\infty$
-- statement:
--   For arbitrary matrices $M^{A\to B}$ and $N^{B\to C}$, $\|NM\|_2\le\|N\|_2\|M\|_\infty$ (Hilbert–Schmidt norm and largest singular value).
--
--   Differences from the source:
--   - encoding: ‖M‖_∞, the largest singular value → Mathlib's L² operator norm of M; reason: the operator norm for Euclidean norms equals the largest singular value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.5, p. xv

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma I.5** (p. xv). For arbitrary matrices `M^{A→B}` and `N^{B→C}`,
`‖NM‖₂ ⩽ ‖N‖₂ ‖M‖_∞`. -/
theorem lemma_I_5 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    (M : Matrix B A ℂ) (N : Matrix C B ℂ) :
    hsNorm (N * M) ≤ hsNorm N * opNorm M := by sorry

end DupuisDecoupling.Decoupling
