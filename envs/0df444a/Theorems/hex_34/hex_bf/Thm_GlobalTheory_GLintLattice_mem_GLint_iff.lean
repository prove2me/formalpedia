-- Prove2me | Theorems.hex_34.hex_bf.Thm_GlobalTheory_GLintLattice_mem_GLint_iff
-- name    : GlobalTheory.GLintLattice.mem_GLint_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:58.881854+00:00
-- url     : https://prove2.me/theorems/34bff8f2-4c4a-4e1c-a893-ea51e02642ef
-- title:
--   GLint Lattice: mem GLint iff
-- statement:
--   The GLint Lattice construction uses the mem GLint iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L34-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L34-L64

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_ac.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdLatticeMapEqIffMemGLintValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.GLintLattice
variable {K : Type} [Field K] (A : ValuationSubring K) {r : ℕ}

theorem GlobalTheory.GLintLattice.mem_GLint_iff (x : GL (Fin r) K) :
    x ∈ Formalism.UG.GLint (Fin r) A.toSubring ↔
      (∀ i j, (x : Matrix (Fin r) (Fin r) K) i j ∈ A) ∧
        (∀ i j, ((x⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) i j ∈ A) := by sorry
