-- Prove2me | Theorems.hex_0c.hex_3c.Thm_CrystallineSemistableComparison_witt_tf
-- name    : CrystallineSemistableComparison.witt_tf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:07:40.889126+00:00
-- url     : https://prove2.me/theorems/0c3c812a-d1f4-533d-ac6b-e8541705a85e
-- title:
--   Crystalline Semistable Comparison: witt tf
-- statement:
--   The Crystalline Semistable Comparison construction uses the witt tf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/ExistsDpPow.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/ExistsDpPow.lean#L51-L54

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow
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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable (l : ℕ) [hl : Fact l.Prime] (k : Type) [Field k] [CharP k l]

theorem CrystallineSemistableComparison.witt_tf : R.TF (WittVector l k) := by sorry
