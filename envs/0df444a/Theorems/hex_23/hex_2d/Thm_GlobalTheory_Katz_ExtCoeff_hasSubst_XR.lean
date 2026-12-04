-- Prove2me | Theorems.hex_23.hex_2d.Thm_GlobalTheory_Katz_ExtCoeff_hasSubst_XR
-- name    : GlobalTheory.Katz.ExtCoeff.hasSubst_XR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:49.056935+00:00
-- url     : https://prove2.me/theorems/232d6434-d08b-5778-ac0c-670dc94b57be
-- title:
--   Ext Coeff: has Subst XR
-- statement:
--   The Ext Coeff construction uses the has Subst XR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpPull2Cob1.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpPull2Cob1.lean#L20-L21

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpPull2Cob1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.ExtCoeff
variable {O E : Type} [CommRing O] [CommRing E] {d : ℕ}

theorem GlobalTheory.Katz.ExtCoeff.hasSubst_XR : HasSubst (fun i : Fin d => (X (Sum.inr i) : MvPowerSeries (Fin d ⊕ Fin d) O)) := by sorry
