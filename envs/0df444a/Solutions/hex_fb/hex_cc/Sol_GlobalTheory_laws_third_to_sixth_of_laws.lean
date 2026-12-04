-- Prove2me | solution 1 for GlobalTheory.laws_third_to_sixth_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:46:39.879996+00:00
-- url     : https://prove2.me/submissions/227cc635-1157-4b07-aa4b-443721944dbc

import Mathlib
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniformisationLawsOfBaseChangeLaws
import Definitions.hex_88.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws5
import Definitions.hex_4d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsSixthOfUnifUniq
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Theorems.hex_25.hex_b3.Thm_GlobalTheory_laws3
import Theorems.hex_39.hex_e4.Thm_GlobalTheory_laws5
import Theorems.hex_d3.hex_e8.Thm_GlobalTheory_lawsSixth_of_unifUniq
import Theorems.hex_b2.hex_0e.Thm_GlobalTheory_uniformisationLaws_of_baseChange_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    Laws → DVR.TwistBaseChangeStatement → Laws3 ∧ Laws4 ∧ Laws5 ∧ Laws6 :=
  fun h ht =>
    ⟨laws3, uniformisationLaws_of_baseChange_laws h.polBaseChange h.globalFns h.secBaseChange ht,
      laws5 h.globalFns h.secBaseChange,
      lawsSixth_of_unifUniq h.globalFns h.secBaseChange h.ample⟩
end GlobalTheory
