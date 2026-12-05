-- Prove2me | Theorems.hex_42.hex_9e.Thm_CrystallineSemistableComparison_HT_untw_ex
-- name    : CrystallineSemistableComparison.HT.untw_ex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:54:53.575526+00:00
-- url     : https://prove2.me/theorems/429e9531-0421-5acd-89c7-201cb28db98b
-- title:
--   HT: untw ex
-- statement:
--   The HT construction uses the untw ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernCocycleAllLevels.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernCocycleAllLevels.lean#L62-L73

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.HT.untw_ex (r : Roots l) (M : Model l K) (x : Hl l (sch.obj (gb M)) ((2 : ℕ) : ℤ) 1) :
    ∃ v : Hl l (sch.obj (gb M)) ((2 : ℕ) : ℤ) 0,
      ∀ n, v.1 n = GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) n (x.1 n) (rootClass (-1) (r.zetaX M n)) := by sorry
