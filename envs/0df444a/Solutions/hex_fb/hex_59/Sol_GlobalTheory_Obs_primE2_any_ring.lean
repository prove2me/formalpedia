-- Prove2me | solution 1 for GlobalTheory.Obs.primE2_any_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:02:42.78159+00:00
-- url     : https://prove2.me/submissions/aedaa40a-43f9-4e84-bc61-e7a2a19f7569

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_a5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegreeTwoExtensionStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveClassDegreeTwoStructureSheafVanishStatement
import Definitions.hex_7b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianStructureCohomologyStatementStatement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegreeTwoAnyRing
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c5.hex_e5.Thm_GlobalTheory_T_abelian_structure_cohomology_statement
import Theorems.hex_6f.hex_4d.Thm_GlobalTheory_T_additiveClassDegreeTwo_structureSheaf_vanish
import Theorems.hex_ac.hex_87.Thm_GlobalTheory_T_primitive_degree_two_extension
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs
namespace GlobalTheory.Obs
theorem _root_.solution : PrimitiveExtendedDegTwoVanish := by
  apply GlobalTheory.T.primitive_degree_two_extension
  apply GlobalTheory.T.additiveClassDegreeTwo_structureSheaf_vanish
  intro R _ A _ g hA hs
  obtain ⟨⟨hfin, hproj, hrk⟩, hw, -, -⟩ := GlobalTheory.T.abelian_structure_cohomology_statement R A g hA hs
  exact ⟨⟨hfin, hproj, hrk⟩, hw⟩
end GlobalTheory.Obs
