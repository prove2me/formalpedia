-- Prove2me | Theorems.hex_07.hex_08.Thm_GlobalTheory_UnitaryGen_single_mem_of_isUnit
-- name    : GlobalTheory.UnitaryGen.single_mem_of_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:23:15.822836+00:00
-- url     : https://prove2.me/theorems/0708e53d-4f37-4738-8456-57de924ff182
-- title:
--   Unitary Gen: single mem of is Unit
-- statement:
--   The Unitary Gen construction uses the single mem of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinUnitaryGroupHermitianLocalEqTop.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdjoinUnitaryGroupHermitianLocalEqTop.lean#L86-L90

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

theorem GlobalTheory.UnitaryGen.single_mem_of_isUnit {n : ℕ} {J : Matrix (Fin n) (Fin n) R} (i j : Fin n) {u : R} (hu : IsUnit u)
    (h : single i j u ∈ uAlg s J) : single i j (1 : R) ∈ uAlg s J := by sorry
