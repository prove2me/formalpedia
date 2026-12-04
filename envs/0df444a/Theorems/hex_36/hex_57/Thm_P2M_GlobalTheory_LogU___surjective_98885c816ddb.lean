-- Prove2me | Theorems.hex_36.hex_57.Thm_P2M_GlobalTheory_LogU___surjective_98885c816ddb
-- name    : P2M_GlobalTheory_LogU___surjective_98885c816ddb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:45.220478+00:00
-- url     : https://prove2.me/theorems/36570ab6-2c05-5000-834c-e92e22c5f504
-- title:
--   P2 M Global Theory Log U   surjective 98885c816ddb: P2 M Global Theory Log U   surjective 98885c816ddb
-- statement:
--   The P2 M Global Theory Log U   surjective 98885c816ddb construction uses the P2 M Global Theory Log U   surjective 98885c816ddb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisLogOneAdd.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAcrisLogOneAdd.lean#L41-L42

import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LogU
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_LogU___surjective_98885c816ddb : Function.Surjective (Per.θ l) := by sorry

alias «GlobalTheory».«LogU».«θ_surjective» := P2M_GlobalTheory_LogU___surjective_98885c816ddb
