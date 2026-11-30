-- Prove2me | Theorems.hex_19.hex_3d.Thm_GlobalTheory_GLintLattice_mulVec_maps_iff
-- name    : GlobalTheory.GLintLattice.mulVec_maps_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:52:53.052919+00:00
-- url     : https://prove2.me/theorems/193d059e-83ed-40b3-841e-ff4ebc6ba2ba
-- title:
--   GLint Lattice: mul Vec maps iff
-- statement:
--   The GLint Lattice construction uses the mul Vec maps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StdLatticeMapEqIffMemGLintValuationSubring.lean#L21-L32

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

theorem GlobalTheory.GLintLattice.mulVec_maps_iff (M : Matrix (Fin r) (Fin r) K) :
    (∀ y : Fin r → K, (∀ i, y i ∈ A) → ∀ i, (M *ᵥ y) i ∈ A) ↔ ∀ i j, M i j ∈ A := by sorry
