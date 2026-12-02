-- Prove2me | Theorems.hex_09.hex_39.Thm_CrystallineSemistableComparison_RootOfUnityLemmas_pick_neg
-- name    : CrystallineSemistableComparison.RootOfUnityLemmas.pick_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:16.065338+00:00
-- url     : https://prove2.me/theorems/0939712c-94dc-53a6-b433-42db973f630d
-- title:
--   Root Of Unity Lemmas: pick neg
-- statement:
--   The Root Of Unity Lemmas construction uses the pick neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/EqZeroOfCast.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/EqZeroOfCast.lean#L18-L20

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_7b.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SecMapZero
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_ee.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_EqZeroOfCast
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison
open GlobalTheory.EtC
open CrystallineSemistableComparison.RootOfUnityLemmas

theorem CrystallineSemistableComparison.RootOfUnityLemmas.pick_neg {α : Type*} [Zero α] {P : α → Prop} (h : ¬ ∃ a, P a) : pick P = 0 := by sorry
