-- Prove2me | Theorems.hex_08.hex_2c.Thm_CrystallineSemistableComparison_Onto_cx_cls_eq_zero
-- name    : CrystallineSemistableComparison.Onto.cx_cls_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:06.944829+00:00
-- url     : https://prove2.me/theorems/082c0298-63fb-5f8b-8a21-ba3c331636e0
-- title:
--   Onto: cx cls eq zero
-- statement:
--   The Onto construction uses the cx cls eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/RelInjOf.lean#L16-L20

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT

theorem CrystallineSemistableComparison.Onto.cx_cls_eq_zero {R : Type} [CommRing R] (Kc : Cx.{1} R) {n : ℕ} (x : Kc.X n) (hx : Kc.d n x = 0) :
    Kc.cls x hx = 0 ↔ x ∈ Kc.B n := by sorry
