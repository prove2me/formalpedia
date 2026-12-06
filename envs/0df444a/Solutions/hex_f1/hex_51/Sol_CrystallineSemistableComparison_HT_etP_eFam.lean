-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.etP_eFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:09.521403+00:00
-- url     : https://prove2.me/submissions/631e1245-569d-4217-bdef-eeca9ed56393

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_86.hex_4b.Thm_CrystallineSemistableComparison_HT_roots_eq
import Theorems.hex_f2.hex_c9.Thm_CrystallineSemistableComparison_HT_eM_one
import Theorems.hex_4b.hex_9b.Thm_CrystallineSemistableComparison_HT_one_ex
import Theorems.hex_ca.hex_2f.Thm_CrystallineSemistableComparison_HT_etale_firstChern_exists
import Theorems.hex_88.hex_6b.Thm_CrystallineSemistableComparison_HT_good_eFam
import Theorems.hex_0e.hex_eb.Thm_CrystallineSemistableComparison_HT_firstChern_cocycle_all_levels
import Theorems.hex_5f.hex_ae.Thm_CrystallineSemistableComparison_E_Main_lcNat
import Theorems.hex_7c.hex_27.Thm_GlobalTheory_CompanionTheory_LcNatProof_lcNat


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
theorem _root_.solution (H : RIn l) (r : Roots l) (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : EtP (eFam lcNat H r K) where
  good := good_eFam H r K
  one M n := eM_one H r M n
  one_ex M := one_ex r M
  first_chern_class_exists M D r' := etale_firstChern_exists M D r'
  c1 M D r' v h C _ G Λ n := firstChern_cocycle_all_levels H r M D v (roots_eq r' r ▸ h) C G Λ n
end CrystallineSemistableComparison.HT
