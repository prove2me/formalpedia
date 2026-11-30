-- Prove2me | Theorems.hex_31.hex_48.Thm_CrystallineSemistableComparison_Onto_CLB_fromSpec_appLE_top
-- name    : CrystallineSemistableComparison.Onto.CLB.fromSpec_appLE_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:14:12.4655+00:00
-- url     : https://prove2.me/theorems/3148339f-88ba-51f7-89c3-ec1c2a90018b
-- title:
--   CLB: from Spec app LE top
-- statement:
--   The CLB construction uses the from Spec app LE top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBKer.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/EtaleChartBaseChange/CLBKer.lean#L16-L21

import Mathlib
import Definitions.hex_33.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBKer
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.CLB

theorem CrystallineSemistableComparison.Onto.CLB.fromSpec_appLE_top {Y : Scheme.{0}} {D : Y.Opens} (hD : IsAffineOpen D)
    (e : (⊤ : (Spec Γ(Y, D)).Opens) ≤ hD.fromSpec ⁻¹ᵁ D) :
    hD.fromSpec.appLE D ⊤ e = (Scheme.ΓSpecIso Γ(Y, D)).inv := by sorry
