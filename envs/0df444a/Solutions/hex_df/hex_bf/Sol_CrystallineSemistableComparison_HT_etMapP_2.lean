-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.etMapP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:32.55085+00:00
-- url     : https://prove2.me/submissions/764a7cd9-599d-427d-ab82-f475520bb05d

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_4b.hex_9b.Thm_CrystallineSemistableComparison_HT_one_ex
import Theorems.hex_e9.hex_e8.Thm_CrystallineSemistableComparison_HT_etP
import Theorems.hex_22.hex_8c.Thm_CrystallineSemistableComparison_HT_EtP_isFirstChern_of_etale_class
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
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (ζ : E.Roots l) : ∃ e : E.EtFam l K, e.Good ∧
    (∀ (M : Model l K) n, e M n 0 (GlobalTheory.EtC.one (l ^ n) _) = CH.oneH _) ∧
    (∀ (M : Model l K) D v, HT.IsEtaleFirstChernUntwisted ζ D v → E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D (e.tMul M v)) ∧
    (∀ (M : Model l K) (D : LineData M.X), ∃ v, HT.IsEtaleFirstChernUntwisted ζ D v) ∧
    ∀ M : Model l K, ∃ v : M.T 0, ∀ k, v.lev k = GlobalTheory.EtC.one _ _ :=
  (etP l K).elim fun e h => ⟨e, h.good, h.one, fun M D v hv => h.isFirstChern_of_etale_class M D ζ v hv, fun M D => h.first_chern_class_exists M D ζ, h.one_ex⟩
end CrystallineSemistableComparison.HT
