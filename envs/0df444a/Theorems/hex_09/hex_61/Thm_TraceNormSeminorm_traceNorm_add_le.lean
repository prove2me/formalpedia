-- Prove2me | Theorems.hex_09.hex_61.Thm_TraceNormSeminorm_traceNorm_add_le
-- name    : TraceNormSeminorm.traceNorm_add_le
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:31:56.282837+00:00
-- url     : https://prove2.me/theorems/09610043-983d-55a8-a2d9-a12f8bda52b1
-- title:
--   The trace norm satisfies the triangle inequality
-- statement:
--   For square complex matrices $M$ and $N$ indexed by a finite type, the trace norm
--   $\|X\|_1 = \mathrm{Re}\,\mathrm{Tr}\,\sqrt{X^{\dagger}X}$ satisfies the triangle inequality:
--   $$ \|M + N\|_1 \;\leq\; \|M\|_1 + \|N\|_1 . $$
-- source:
--   Derived statements, proved here from the accepted trace-norm duality BenyOreshkov.AQEC.traceNorm_dual, bridged from WildeQIT.traceNorm to QAlgorithms.traceNorm. Mathlib carries no Schatten-1, nuclear or trace-class norm on matrices (only the L2 operator and Frobenius norms), so there is no normed structure to inherit these from, and a direct proof would need polar decomposition or an SVD factorisation, neither of which Mathlib has. An analogous homogeneity statement exists in the QEC.Semantics stack over an abstract Operator H; these are over Matrix n n C with QAlgorithms.traceNorm.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace TraceNormSeminorm

/-- The trace norm satisfies the triangle inequality. -/
theorem traceNorm_add_le {n : Type} [Fintype n] [DecidableEq n] (M N : Matrix n n ℂ) :
    QAlgorithms.traceNorm (M + N) ≤ QAlgorithms.traceNorm M + QAlgorithms.traceNorm N := by
  sorry

end TraceNormSeminorm
