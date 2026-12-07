-- Prove2me | solution 1 for UpperTheory.Gal.Seam.hopExS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:56:04.061855+00:00
-- url     : https://prove2.me/submissions/29ae2da4-b581-4142-94a7-fd8d11412b70

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_cf.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PHopSpec
import Definitions.hex_b1.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PEtGood
import Definitions.hex_08.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PEtnGood
import Definitions.hex_d2.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PEtTr
import Definitions.hex_e6.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PFEtBasic
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
import Definitions.hex_3e.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcGood
import Definitions.hex_eb.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcGal
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcSplits
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_3a.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PGalClos
import Definitions.hex_be.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PGalClosD
import Definitions.hex_58.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POrdEx
import Definitions.hex_ef.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POrdStep
import Definitions.hex_f1.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POpEx
import Definitions.hex_98.hex_49.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POpTr
import Definitions.hex_06.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POpEt
import Definitions.hex_f5.hex_60.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PullIdentityMove
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_HopExS
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_12.hex_d7.Thm_UpperTheory_Gal_G3_pBcGal
import Theorems.hex_56.hex_70.Thm_UpperTheory_Gal_G3_pBcGood
import Theorems.hex_de.hex_6c.Thm_UpperTheory_Gal_G3_pBcSplits
import Theorems.hex_8e.hex_34.Thm_UpperTheory_Gal_G3_pEtGood
import Theorems.hex_ce.hex_16.Thm_UpperTheory_Gal_G3_pEtTr
import Theorems.hex_5f.hex_d1.Thm_UpperTheory_Gal_G3_pEtnGood
import Theorems.hex_70.hex_e6.Thm_UpperTheory_Gal_G3_pFEtBasic
import Theorems.hex_53.hex_d3.Thm_UpperTheory_Gal_G3_pGalClos
import Theorems.hex_9d.hex_df.Thm_UpperTheory_Gal_G3_pGalClosD
import Theorems.hex_80.hex_a6.Thm_UpperTheory_Gal_G3_pHopSpec
import Theorems.hex_aa.hex_53.Thm_UpperTheory_Gal_G3_pIsoPts
import Theorems.hex_e5.hex_69.Thm_UpperTheory_Gal_G3_pOpBc
import Theorems.hex_3d.hex_3a.Thm_UpperTheory_Gal_G3_pOpEt
import Theorems.hex_81.hex_3e.Thm_UpperTheory_Gal_G3_pOpEx
import Theorems.hex_7f.hex_8c.Thm_UpperTheory_Gal_G3_pOpTr
import Theorems.hex_44.hex_f5.Thm_UpperTheory_Gal_G3_pOrdEx
import Theorems.hex_e4.hex_56.Thm_UpperTheory_Gal_G3_pOrdStep
import Theorems.hex_c3.hex_fe.Thm_UpperTheory_Gal_G3_pPtsOfSplits
import Theorems.hex_40.hex_3d.Thm_UpperTheory_Gal_G3_pSplitsBasic
import Theorems.hex_22.hex_85.Thm_UpperTheory_Gal_G3_pSplitsPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.Gal.Seam
private theorem bcSplits : UpperTheory.Gal.G3.BcSplits :=
  UpperTheory.Gal.G3.pBcSplits (UpperTheory.Gal.G3.pSplitsBasic (UpperTheory.Gal.G3.pSplitsPts UpperTheory.Gal.G3.pIsoPts) UpperTheory.Gal.G3.pPtsOfSplits)
private theorem hopSpec : UpperTheory.Gal.G3.HopSpec :=
  UpperTheory.Gal.G3.pHopSpec
    (UpperTheory.Gal.G3.pEtGood (UpperTheory.Gal.G3.pEtnGood (UpperTheory.Gal.G3.pFEtBasic UpperTheory.Gal.G3.pPtsOfSplits) UpperTheory.Gal.G3.pEtTr))
    (UpperTheory.Gal.G3.pBcGood bcSplits (UpperTheory.Gal.G3.pBcGal bcSplits))
    (UpperTheory.Gal.G3.pGalClos (UpperTheory.Gal.G3.pGalClosD (UpperTheory.Gal.G3.pSplitsPts UpperTheory.Gal.G3.pIsoPts)
      (UpperTheory.Gal.G3.pOrdEx UpperTheory.Gal.G3.pOrdStep)))
    (UpperTheory.Gal.G3.pOpEx UpperTheory.Gal.G3.pOpTr) UpperTheory.Gal.G3.pOpTr UpperTheory.Gal.G3.pOpEt
    (UpperTheory.Gal.G3.pOpBc bcSplits (UpperTheory.Gal.G3.pBcGal bcSplits)) bcSplits
end

set_option autoImplicit false
open UpperTheory.Gal.Seam
namespace UpperTheory.Gal.Seam
theorem _root_.solution :
    True → HopEx := by
  intro _ l _ k Ω _ _ _ _ _ H hN g
  obtain ⟨d, hd⟩ := hN.2.2 g
  have hl : (l : k) ≠ 0 := by
    intro h
    have h0 : (l : Ω) = 0 := by rw [← map_natCast (algebraMap k Ω), h, map_zero]
    exact (Fact.out : l.Prime).ne_zero (Nat.cast_eq_zero.mp h0)
  exact (hopSpec l hl H Ω g d hd).1
end UpperTheory.Gal.Seam
