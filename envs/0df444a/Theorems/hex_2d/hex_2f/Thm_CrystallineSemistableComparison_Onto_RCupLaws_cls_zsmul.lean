-- Prove2me | Theorems.hex_2d.hex_2f.Thm_CrystallineSemistableComparison_Onto_RCupLaws_cls_zsmul
-- name    : CrystallineSemistableComparison.Onto.RCupLaws.cls_zsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:06.411715+00:00
-- url     : https://prove2.me/theorems/2d2fa806-d87f-5aef-b94a-d0f94241bfca
-- title:
--   RCup Laws: cls zsmul
-- statement:
--   The RCup Laws construction uses the cls zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L200-L205

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c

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
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC

theorem CrystallineSemistableComparison.Onto.RCupLaws.cls_zsmul {R : Type} [CommRing R] {K : Cx.{w} R} {n : ℕ} (k : ℤ) (a : K.X n) (ha : K.d n a = 0)
    (hb : K.d n (k • a) = 0) : K.cls (k • a) hb = k • K.cls a ha := by sorry
