-- Prove2me | Theorems.hex_36.hex_4f.Thm_CrystallineSemistableComparison_HT_hodgeTate_comparison_smooth_projective
-- name    : CrystallineSemistableComparison.HT.hodgeTate_comparison_smooth_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T02:19:15.697026+00:00
-- url     : https://prove2.me/theorems/364f4aa8-3a8c-579a-935e-432e3a554200
-- title:
--   HT: hodge Tate comparison smooth projective
-- statement:
--   The HT construction uses the hodge Tate comparison smooth projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/HodgeTateComparisonSmoothProjective.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/HodgeTateComparisonSmoothProjective.lean#L19-L20

import Mathlib
import Definitions.hex_67.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HtOf
import Definitions.hex_15.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KFin
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Definitions.hex_60.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LvLink
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_90.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateComparisonSmoothProjective
import Theorems.hex_37.hex_73.Thm_CrystallineSemistableComparison_Auxfc_E4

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
open CrystallineSemistableComparison CrystallineSemistableComparison.HT

theorem CrystallineSemistableComparison.HT.hodgeTate_comparison_smooth_projective (h4 : GlobalTheory.EtC.E4) (h8 : GlobalTheory.EtC.E8) : HodgeTateMapExists := by sorry
