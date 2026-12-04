-- Prove2me | Theorems.hex_28.hex_c0.Thm_CrystallineSemistableComparison_PAlg_IsTest_intClosed
-- name    : CrystallineSemistableComparison.PAlg.IsTest.intClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:39:38.270759+00:00
-- url     : https://prove2.me/theorems/28c0574d-91c2-56b1-8baa-5c06c4d48008
-- title:
--   Is Test: int Closed
-- statement:
--   The Is Test construction uses the int Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L72-L73

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}

theorem CrystallineSemistableComparison.PAlg.IsTest.intClosed (h : A.IsTest) (x : A.Ug) (hx : IsIntegral A.U x) : ∃ y, algebraMap A.U A.Ug y = x := by sorry
