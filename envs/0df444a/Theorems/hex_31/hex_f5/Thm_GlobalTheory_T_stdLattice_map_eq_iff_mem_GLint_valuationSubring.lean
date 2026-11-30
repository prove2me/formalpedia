-- Prove2me | Theorems.hex_31.hex_f5.Thm_GlobalTheory_T_stdLattice_map_eq_iff_mem_GLint_valuationSubring
-- name    : GlobalTheory.T.stdLattice_map_eq_iff_mem_GLint_valuationSubring
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:53.602066+00:00
-- url     : https://prove2.me/theorems/31f5bf6a-a605-453c-a3af-45475a3193b0
-- title:
--   T: std Lattice map eq iff mem GLint valuation Subring
-- statement:
--   The T construction uses the std Lattice map eq iff mem GLint valuation Subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubringStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubringStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ac.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdLatticeMapEqIffMemGLintValuationSubring
import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_72.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdLatticeMapEqIffMemGLintValuationSubringStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stdLattice_map_eq_iff_mem_GLint_valuationSubring : ∀ (K : Type) [Field K] (A : ValuationSubring K) (r : ℕ) (x : GL (Fin r) K), (Submodule.span A (Set.range (Pi.basisFun K (Fin r)))).map ((x : Matrix (Fin r) (Fin r) K).mulVecLin.restrictScalars A) = Submodule.span A (Set.range (Pi.basisFun K (Fin r))) ↔ x ∈ Formalism.UG.GLint (Fin r) A.toSubring := by sorry
