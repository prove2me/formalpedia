-- Prove2me | solution 1 for UpperTheory.V.Br.quadBC0_of_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:27:56.069128+00:00
-- url     : https://prove2.me/submissions/a5c51df9-c2a6-4e75-8069-59045457a453

import Definitions.hex_24.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBC0OfQuadBaseChange
import Definitions.hex_5b.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBC
import Definitions.hex_96.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_BcAtt0
import Definitions.hex_da.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_ConjAlgebraMap
import Definitions.hex_e9.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_BcDual0
import Definitions.hex_0c.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_ExistenceOfGaloisRepresentationsOfHyp
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_RealExistenceFromPublished
import Definitions.hex_e4.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_QuadBCwOfQuadBC0
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_69.hex_6a.Thm_UpperTheory_V_Br_normQuad
import Theorems.hex_9b.hex_da.Thm_UpperTheory_V_Br_selfIso
import Theorems.hex_e0.hex_3b.Thm_UpperTheory_V_Br_weakEx
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
open UpperTheory UpperTheory.V UpperTheory.V.Br
namespace UpperTheory.V.Br
theorem _root_.solution (art : GlobalTheory.Published.GlobalArtinReciprocity) (smo : StrongMultOneReal) (cyc : CyclicBaseChange) : QuadBC0 :=
  fun F E _ _ _ _ _ _ _ h2 a _ ha π _ => (weakEx cyc F E h2 a ha π).imp_left fun ⟨η, hη, ht⟩ =>
    ⟨η, normQuad art F E h2 η hη, selfIso smo F a ha π η (h2 ▸ hη.2.1) ht⟩
end UpperTheory.V.Br
