-- Prove2me | Theorems.hex_22.hex_8c.Thm_CrystallineSemistableComparison_HT_EtP_isFirstChern_of_etale_class
-- name    : CrystallineSemistableComparison.HT.EtP.isFirstChern_of_etale_class
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:52:14.846484+00:00
-- url     : https://prove2.me/theorems/228cc4c3-575e-5361-858b-74d036f4d989
-- title:
--   Et P: is First Chern of etale class
-- statement:
--   The Et P construction uses the is First Chern of etale class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernCocycleAllLevels.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/FirstChernCocycleAllLevels.lean#L120-L123

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv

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

theorem CrystallineSemistableComparison.HT.EtP.isFirstChern_of_etale_class {e : E.EtFam l K} (h : EtP e) (M : Model l K) (D : LineData M.X) (r : Roots l) (v : M.T 2) (hv : IsEtaleFirstChernUntwisted r D v) :
    E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D (e.tMul M v) := by sorry
