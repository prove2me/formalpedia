-- Prove2me | Theorems.hex_09.hex_fb.Thm_GlobalTheory_UnitaryGen_isUnit_det_diagonal
-- name    : GlobalTheory.UnitaryGen.isUnit_det_diagonal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:15:10.956853+00:00
-- url     : https://prove2.me/theorems/09fbb0e1-a742-5ca2-a0af-c5aebf1a28e7
-- title:
--   Unitary Gen: is Unit det diagonal
-- statement:
--   The Unitary Gen construction uses the is Unit det diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinUnitaryGroupHermitianLocalEqTop.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinUnitaryGroupHermitianLocalEqTop.lean#L55-L57

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_bf.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
noncomputable section
open GlobalTheory GlobalTheory.UnitaryGen
variable {R : Type} [CommRing R] (s : R →+* R)

theorem GlobalTheory.UnitaryGen.isUnit_det_diagonal {n : ℕ} {d : Fin n → R} (hdu : ∀ k, IsUnit (d k)) : IsUnit (diagonal d).det := by sorry
