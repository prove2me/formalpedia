-- Prove2me | Theorems.hex_21.hex_c8.Thm_GlobalTheory_PMon_blockDiagonal_map_mulVec
-- name    : GlobalTheory.PMon.blockDiagonal_map_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:49:44.466983+00:00
-- url     : https://prove2.me/theorems/21c81710-7e6b-5f60-b800-e7ce4f3f72a6
-- title:
--   PMon: block Diagonal map mul Vec
-- statement:
--   The PMon construction uses the block Diagonal map mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryRestrictionScalarsBlockZero.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryRestrictionScalarsBlockZero.lean#L13-L18

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
import Definitions.hex_cb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryRestrictionScalarsBlockZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon
open Matrix

theorem GlobalTheory.PMon.blockDiagonal_map_mulVec {R S : Type*} [CommSemiring R] [CommSemiring S] {n : Type} [Fintype n]
    [DecidableEq n] {r : ℕ} (D : Fin r → Matrix n n R) (f : R →+* S) (w : n × Fin r → S) (i : n) (k : Fin r) :
    ((blockDiagonal D).map f *ᵥ w) (i, k) = ((D k).map f *ᵥ fun j => w (j, k)) i := by sorry
