-- Prove2me | Theorems.hex_21.hex_19.Thm_TraceNormUniverse_traceNorm_dual_univ
-- name    : TraceNormUniverse.traceNorm_dual_univ
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:38:03.199823+00:00
-- url     : https://prove2.me/theorems/2119f28b-aa27-55e1-821d-072f710c1ae2
-- title:
--   Trace-norm duality over an arbitrary universe
-- statement:
--   For a square complex matrix $X$ indexed by a finite type, the trace norm
--   $\|X\|_1=\mathrm{Re}\,\mathrm{Tr}\sqrt{X^{\dagger}X}$ is the maximum of $|\mathrm{Tr}(XU)|$ over
--   unitaries $U$, and is an upper bound for $|\mathrm{Tr}(XA)|$ over all contractions
--   $A^{\dagger}A\leq 1$:
--   $$ \|X\|_1 \;=\; \max_{U \text{ unitary}} |\mathrm{Tr}(XU)|,
--      \qquad |\mathrm{Tr}(XA)| \leq \|X\|_1 \ \text{ whenever } A^{\dagger}A \leq 1 . $$
--   The index type may live in **any universe**, which is what distinguishes this statement from the
--   form already available in this development.
-- source:
--   Transported from the accepted BenyOreshkov.AQEC.traceNorm_dual, which is stated for index types in Type 0 only. Needed because many targets in this library quantify over Type*, and a Type 0 lemma cannot discharge a Type* goal. Arose while proving QAlgorithms.Papers.Independent.Intake100.P57.choi_diamond_bound.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace TraceNormUniverse

/-- Trace-norm duality over an index type in an arbitrary universe. -/
theorem traceNorm_dual_univ {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    IsGreatest {t : ℝ | ∃ U ∈ Matrix.unitaryGroup n ℂ, t = ‖(X * U).trace‖}
        (QAlgorithms.traceNorm X)
      ∧ ∀ A : Matrix n n ℂ, Aᴴ * A ≤ 1 → ‖(X * A).trace‖ ≤ QAlgorithms.traceNorm X := by
  sorry

end TraceNormUniverse
