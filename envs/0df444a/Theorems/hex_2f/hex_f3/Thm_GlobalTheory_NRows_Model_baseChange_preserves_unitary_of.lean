-- Prove2me | Theorems.hex_2f.hex_f3.Thm_GlobalTheory_NRows_Model_baseChange_preserves_unitary_of
-- name    : GlobalTheory.NRows.Model.baseChange_preserves_unitary_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:59:55.029491+00:00
-- url     : https://prove2.me/theorems/2ff3f201-fe11-52dd-a3cd-c67b4f3be510
-- title:
--   Model: base Change preserves unitary of
-- statement:
--   The Model construction uses the base Change preserves unitary of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L69-L72

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_90.hex_89.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_baseChange_preserves_unitary_of
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_PrimeDegreeVariant_baseChange_preserves_unitary_of
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy

theorem GlobalTheory.NRows.Model.baseChange_preserves_unitary_of {hL : GlobalTheory.Published.LocalLanglandsGL} {D : D7} (h : PartsGive D) (I : Inputs hL D) (a : RowsA D) (b : RowsB D) :
    SumRepresentations.Conclusion1 D := by sorry
