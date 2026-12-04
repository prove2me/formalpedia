-- Prove2me | Theorems.hex_08.hex_dc.Thm_GlobalTheory_LogU_isLogJ_add
-- name    : GlobalTheory.LogU.isLogJ_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:46:47.711964+00:00
-- url     : https://prove2.me/theorems/08dcb161-03ee-5394-8f45-b1a4cff178a7
-- title:
--   Log U: is Log J add
-- statement:
--   The Log U construction uses the is Log J add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAcrisLogOneAddAddOfMul.lean#L47-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAcrisLogOneAddAddOfMul.lean#L47-L86

import Mathlib
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisEqZeroOfForallDvd
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisLogOneAdd
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZeroStatement
import Definitions.hex_e3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvdStatement
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAcrisLogOneAddAddOfMul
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

theorem GlobalTheory.LogU.isLogJ_add : ∀ (l : ℕ) [Fact l.Prime] (a b : Per.Ainf l) (y y' : Per.Acris l), GlobalTheory.LogU.InJ a →
    GlobalTheory.LogU.InJ b → GlobalTheory.LogU.IsLogJ a y → GlobalTheory.LogU.IsLogJ b y' → GlobalTheory.LogU.IsLogJ (a + b + a * b) (y + y') := by sorry
