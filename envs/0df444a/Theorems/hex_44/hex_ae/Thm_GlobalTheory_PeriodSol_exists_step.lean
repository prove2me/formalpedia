-- Prove2me | Theorems.hex_44.hex_ae.Thm_GlobalTheory_PeriodSol_exists_step
-- name    : GlobalTheory.PeriodSol.exists_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:32:42.771669+00:00
-- url     : https://prove2.me/theorems/44aeac79-a9b7-51b6-b4f6-5275c834f764
-- title:
--   Period Sol: exists step
-- statement:
--   The Period Sol construction uses the exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfFrobeniusIterateEqXiMul.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAinfFrobeniusIterateEqXiMul.lean#L65-L86

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfFrobeniusIterateEqXiMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PeriodSol
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PeriodSol.exists_step (e : Per.Fl l) (he : GlobalTheory.MemLoc.IsEps e) (n : ℕ) (hn : 0 < n) (c : Per.Ainf l) :
    ∃ y : Per.Fl l, (l : Per.Ainf l) ∣
      c + ((⇑(Per.φA l))^[n] (Per.tm y) - GlobalTheory.MemLoc.xi e * Per.tm y) := by sorry
