-- Prove2me | Theorems.hex_1d.hex_9e.Thm_GlobalTheory_HilbertInClosure_numberField_qb
-- name    : GlobalTheory.HilbertInClosure.numberField_qb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:34:05.235432+00:00
-- url     : https://prove2.me/theorems/1d9e012f-5997-5b4f-ab6a-0027f6696c36
-- title:
--   Hilbert In Closure: number Field qb
-- statement:
--   The Hilbert In Closure construction uses the number Field qb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqOfIsAlgebraic.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsEqOfIsAlgebraic.lean#L26-L27

import Mathlib
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAlgHomRayField
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.Host GlobalTheory.Published GlobalTheory.NT GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HilbertInClosure

theorem GlobalTheory.HilbertInClosure.numberField_qb (ι : Qb →+* ℂ) (M : IntermediateField ℚ ℂ) [NumberField M] : NumberField (qb ι M) := by sorry
