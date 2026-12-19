-- Prove2me | solution 1 for UpperTheory.Lit.Dz.narrowBig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:37:35.265891+00:00
-- url     : https://prove2.me/submissions/a099a9c7-8452-4ae0-9718-b205c590a26a

import Definitions.hex_8d.hex_57.Def_Development_DiscreteGroups_GlobalIrreducibility_NarrowBigHolds
import Definitions.hex_bc.hex_eb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_MultiIrr
import Definitions.hex_a3.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_DzNarrow
import Theorems.hex_1a.hex_ab.Thm_UpperTheory_Lit_Dz_genSph
import Theorems.hex_5f.hex_87.Thm_DiscreteGroups_sglob_DzType_dig
import Theorems.hex_35.hex_5c.Thm_DiscreteGroups_sglob_DzType_galEps_of_art
import Theorems.hex_ad.hex_a3.Thm_DiscreteGroups_sglob_DzType_lCusp
import Theorems.hex_a4.hex_5c.Thm_DiscreteGroups_sglob_DzType_lDepth
import Theorems.hex_ce.hex_7f.Thm_DiscreteGroups_sglob_DzType_lFE
import Theorems.hex_71.hex_79.Thm_DiscreteGroups_sglob_DzType_lFinPair
import Theorems.hex_d9.hex_df.Thm_DiscreteGroups_sglob_DzType_lKondo
import Theorems.hex_66.hex_67.Thm_DiscreteGroups_sglob_DzType_lMatchBig_of
import Theorems.hex_f9.hex_a6.Thm_DiscreteGroups_sglob_DzType_lOneOf
import Theorems.hex_3f.hex_83.Thm_DiscreteGroups_sglob_DzType_lPin_of_dig
import Theorems.hex_1a.hex_63.Thm_DiscreteGroups_sglob_DzType_lPsi
import Theorems.hex_54.hex_c4.Thm_DiscreteGroups_sglob_DzType_lRed
import Theorems.hex_25.hex_5f.Thm_DiscreteGroups_sglob_DzType_lTame
import Theorems.hex_ca.hex_05.Thm_DiscreteGroups_sglob_DzType_lTameRec
import Theorems.hex_e2.hex_08.Thm_DiscreteGroups_sglob_DzType_lTw
import Theorems.hex_b8.hex_43.Thm_DiscreteGroups_sglob_DzType_narrowBig_of
import Theorems.hex_ea.hex_2b.Thm_DiscreteGroups_sglob_LConv_cuspGen
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_e4.Thm_GlobalTheory_T_chevalley_units
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands Matrix DiscreteGroups.sglob.DzType
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Dz
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Lit.Dz
theorem _root_.solution (art : GlobalTheory.Published.GlobalArtinReciprocity) (hL : GlobalTheory.Published.LocalLanglandsGL) : NarrowBig :=
  narrowBig_of lCusp lDepth lTame
    (lMatchBig_of lCusp lDepth (lOneOf (lTameRec art GlobalTheory.T.chevalley_units)) (lPin_of_dig dig) lKondo (lFinPair lFE) lPsi genSph
      (lRed DiscreteGroups.sglob.LConv.cuspGen) lTw (galEps_of_art (fun L Ω _ _ _ _ _ A v h => by
        obtain ⟨rc, ⟨a, ha, -⟩, -⟩ := hL.1 L Ω A v h
        exact ⟨a, ha⟩) (lTameRec art GlobalTheory.T.chevalley_units)))
end UpperTheory.Lit.Dz
