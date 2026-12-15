-- Prove2me | Theorems.hex_1d.hex_49.Thm_DiamondNorm_le_diamond_of_cp_sub
-- name    : DiamondNorm.le_diamond_of_cp_sub
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:11:20.747712+00:00
-- url     : https://prove2.me/theorems/1d4959d7-e9d0-563f-a1d6-1376d309f270
-- title:
--   The diamond norm dominates every normalised test value
-- statement:
--   For a difference $T_0 - T_1$ of two completely positive maps and any test operator $X$ with
--   $\|X\|_1 \leq 1$,
--   $$ \bigl\|(\mathrm{id} \otimes (T_0 - T_1))(X)\bigr\|_1 \;\leq\; \|T_0 - T_1\|_{\diamond} . $$
--
--   In particular a hypothesis $\|T_0 - T_1\|_{\diamond} < \varepsilon$ yields a strict bound on the
--   trace-norm distance of the two outputs on every normalised test operator, including entangled ones.
-- source:
--   Derived statements, proved here, about the input-stabilized rectangular diamond norm of arXiv:2609.30762v1, PDF pp.4-5 as frozen in this intake. The defining supremum is over a set that must be shown bounded before anything can be derived from a diamond-norm hypothesis; these statements establish that for a difference of completely positive maps and record the resulting comparison.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P69

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace DiamondNorm

theorem le_diamond_of_cp_sub {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (T0 T1 : Superop A B) (h0 : CP T0) (h1 : CP T1)
    (X : Matrix (A × A) (A × A) ℂ) (hX : traceNorm X ≤ 1) :
    traceNorm (idTensorSuperop (R := A) (T0 - T1) X) ≤ diamond (T0 - T1) := by
  sorry

end DiamondNorm
