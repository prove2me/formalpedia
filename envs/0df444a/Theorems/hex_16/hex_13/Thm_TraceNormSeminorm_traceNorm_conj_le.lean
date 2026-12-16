-- Prove2me | Theorems.hex_16.hex_13.Thm_TraceNormSeminorm_traceNorm_conj_le
-- name    : TraceNormSeminorm.traceNorm_conj_le
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:37:28.450718+00:00
-- url     : https://prove2.me/theorems/16131028-9137-5fce-8636-803f2e5e6fd4
-- title:
--   Conjugation scales the trace norm by the squared operator norm
-- statement:
--   For square complex matrices $B$ and $M$ indexed by a finite type, conjugating by $B$ scales the
--   trace norm by at most the squared operator norm:
--   $$ \|B M B^{\dagger}\|_1 \;\leq\; \|B\|_{\infty}^{2}\,\|M\|_1 , $$
--   where $\|\cdot\|_1$ is the trace norm $\mathrm{Re}\,\mathrm{Tr}\sqrt{X^{\dagger}X}$ and
--   $\|\cdot\|_{\infty}$ is the $L^2$ operator norm.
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
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal Matrix.Norms.L2Operator

noncomputable section

namespace TraceNormSeminorm

/-- Conjugation scales the trace norm by at most the squared operator norm. -/
theorem traceNorm_conj_le {n : Type} [Fintype n] [DecidableEq n] (B M : Matrix n n ℂ) :
    QAlgorithms.traceNorm (B * M * Bᴴ) ≤ specNorm B ^ 2 * QAlgorithms.traceNorm M := by
  sorry

end TraceNormSeminorm
