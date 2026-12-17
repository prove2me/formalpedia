-- Prove2me | solution 1 for GlobalTheory.T.jet_base_change_of_deformation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:46:32.075477+00:00
-- url     : https://prove2.me/submissions/dfeceba9-5d23-4852-8328-346dba57b256

import Mathlib
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformation
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_0c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformationStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b0.hex_88.Thm_GlobalTheory_LatJet_jetBC_of_grothendieckDeformation_abelianDeRham


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.Published.AbelianDeRham → JetBC := by
  first | exact @GlobalTheory.LatJet.jetBC_of_grothendieckDeformation_abelianDeRham | exact GlobalTheory.LatJet.jetBC_of_grothendieckDeformation_abelianDeRham | (intros; apply GlobalTheory.LatJet.jetBC_of_grothendieckDeformation_abelianDeRham <;> assumption)
end _root_.GlobalTheory.T
