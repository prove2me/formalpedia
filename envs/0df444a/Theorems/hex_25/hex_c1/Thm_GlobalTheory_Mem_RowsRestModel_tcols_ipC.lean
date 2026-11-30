-- Prove2me | Theorems.hex_25.hex_c1.Thm_GlobalTheory_Mem_RowsRestModel_tcols_ipC
-- name    : GlobalTheory.Mem.RowsRestModel.tcols_ipC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:08.210693+00:00
-- url     : https://prove2.me/theorems/25c159cf-d97c-5265-9f45-3f46ba429838
-- title:
--   Rows Rest Model: tcols ip C
-- statement:
--   The Rows Rest Model construction uses the tcols ip C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L275-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L275-L282

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}

theorem GlobalTheory.Mem.RowsRestModel.tcols_ipC (C : Cols B) (u : B.Word) (x y : ((tcols C).mem u).C.cls 0 → Unit → ℂ) :
    ((tcols C).fm u).ipC 0 x y = ∑ c, starRingEnd ℂ (x c ()) * y c () := by sorry
