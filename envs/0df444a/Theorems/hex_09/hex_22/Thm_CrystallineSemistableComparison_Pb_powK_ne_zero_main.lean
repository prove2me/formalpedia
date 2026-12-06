-- Prove2me | Theorems.hex_09.hex_22.Thm_CrystallineSemistableComparison_Pb_powK_ne_zero_main
-- name    : CrystallineSemistableComparison.Pb.powK_ne_zero_main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:33:34.568193+00:00
-- url     : https://prove2.me/theorems/0922c331-713b-5a7d-8e84-6ccb8aac7f82
-- title:
--   Pb: pow K ne zero main
-- statement:
--   The Pb construction uses the pow K ne zero main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PowTop.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/PowTop.lean#L16-L20

import Mathlib
import Definitions.hex_77.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKNeZeroOf
import Definitions.hex_92.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeometricGenericComponents
import Definitions.hex_4c.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ResidStmt
import Definitions.hex_ed.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExact
import Definitions.hex_98.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowTop
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0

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
open CategoryTheory AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.powK_ne_zero_main {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [ConnectedSpace X] (d : ℕ) [SmoothOfRelativeDimension d q] (D : E.LineData X) (hD : IsTautologicalLine q D) (c : HdR q 2)
    (hc : IsFirstChernDeRham q D c) : powK q c d ≠ 0 := by sorry
