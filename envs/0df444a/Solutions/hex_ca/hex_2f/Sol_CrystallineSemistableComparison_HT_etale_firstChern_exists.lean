-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.etale_firstChern_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:13.96778+00:00
-- url     : https://prove2.me/submissions/526ab7a4-de1a-4aa3-84f3-e17ad0d53e2e

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_42.hex_9e.Thm_CrystallineSemistableComparison_HT_untw_ex
import Theorems.hex_5f.hex_a4.Thm_CrystallineSemistableComparison_E_Main_chern_class_compatible_system
import Theorems.hex_51.hex_81.Thm_CrystallineSemistableComparison_E_Main_lineBC
import Theorems.hex_f0.hex_98.Thm_CrystallineSemistableComparison_E_Main_lineMap
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_0e.hex_0b.Thm_CrystallineSemistableComparison_E_isUnit_gb
import Theorems.hex_ef.hex_ad.Thm_GlobalTheory_CompanionTheory_ChernSys_chern_class_compatible_system
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_CompanionTheory_LineBase_lineBC
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_EtC_RedCoef_a11
import Theorems.hex_f5.hex_f9.Thm_GlobalTheory_EtC_TensLocBij_surj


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
theorem _root_.solution (M : Model l K) (D : LineData M.X) (r : Roots l) : ∃ v, IsEtaleFirstChernUntwisted r D v :=
  (lineBC (gb M) M.X (pullback.fst _ _ ≫ pullback.fst _ _) D).elim fun D' a => a.elim fun π hD =>
    (lineMap _ D').elim fun L hL =>
      (@chern_class_compatible_system etIn.a2 etIn.a11 l _ D'.Y (gb M) D'.f D'.sm D'.surj (isUnit_gb M) L).2.elim fun x hx =>
        (untw_ex r M x).elim fun v hv =>
          Exists.intro v (Exists.intro D' (Exists.intro π (Exists.intro L (Exists.intro (fun n => x.1 n)
            (And.intro hD (And.intro hL (And.intro hx hv)))))))
end CrystallineSemistableComparison.HT
