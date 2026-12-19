-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.wide_of_cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T16:06:33.619856+00:00
-- url     : https://prove2.me/submissions/6dce9fd9-9e5b-46c6-b6b5-81cb9b7cee47

import Definitions.hex_e0.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_Sym3AutKOf
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_96.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_BcAtt0
import Definitions.hex_e6.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_WeakEx
import Definitions.hex_02.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_NormQuad
import Definitions.hex_63.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_SelfIso
import Definitions.hex_5a.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_WideOfCyclic
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_62.hex_97.Thm_UpperTheory_V_Af_Bc_irrBasic
import Theorems.hex_64.hex_dd.Thm_UpperTheory_V_Af_Bc_noTwist
import Theorems.hex_0e.hex_e7.Thm_UpperTheory_V_Br_bcAtt0
import Theorems.hex_69.hex_6a.Thm_UpperTheory_V_Br_normQuad
import Theorems.hex_9b.hex_da.Thm_UpperTheory_V_Br_selfIso
import Theorems.hex_e0.hex_3b.Thm_UpperTheory_V_Br_weakEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc
open UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
namespace UpperTheory.V.Z.Bc
theorem _root_.solution (hP : Hypotheses₂) (cyc : CyclicBaseChange) : Wide := ⟨by
  intro F E Ω _ _ _ _ _ _ _ _ _ _ _ _ l _ ι hE n hn r hr ⟨π, hreg, hatt⟩ hirr
  obtain ⟨P, hBC⟩ := (Br.weakEx cyc F E hE n hn π).resolve_left fun ⟨η, hη, ht⟩ =>
    Bc.noTwist hP F E Ω l ι hE n r π hr hatt hirr η (Br.normQuad hP.litN.aut.art F E hE η hη)
      (Br.selfIso hP.smoR F n hn π η (hE ▸ hη.2.1) ht)
  have h := Br.bcAtt0 F E Ω l ι n r π P hBC
  exact ⟨P, h.1 hreg, h.2 hatt ((Bc.irrBasic.1 _ Unit _ n _).2.1 hirr)⟩⟩
end UpperTheory.V.Z.Bc
