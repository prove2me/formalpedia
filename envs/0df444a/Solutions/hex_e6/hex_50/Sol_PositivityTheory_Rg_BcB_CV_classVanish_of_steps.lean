-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.classVanish_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:36.614499+00:00
-- url     : https://prove2.me/submissions/6c419b30-50df-486a-bb79-e9e7d6c226d9

import Definitions.hex_ae.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PfQMap
import Definitions.hex_37.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_LintegralIndicatorNeTop
import Definitions.hex_ea.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EnormOfRealToRealLe
import Definitions.hex_47.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PQProd
import Definitions.hex_fb.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_QuotIntegralMulRight
import Definitions.hex_97.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PLocTor
import Definitions.hex_0b.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_POneVanish
import Definitions.hex_b7.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PTwoVanish
import Definitions.hex_e3.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_CVEmbInfSelf
import Definitions.hex_18.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PFamAt
import Definitions.hex_d0.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PAdTop
import Definitions.hex_05.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PCutInt
import Definitions.hex_0b.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_ExistsMeasure
import Definitions.hex_1d.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsClosedEmbeddingSlice
import Definitions.hex_6b.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_PClassVanish
import Definitions.hex_d0.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_ClassVanishOfSteps
import Theorems.hex_05.hex_75.Thm_PositivityTheory_Rg_BcB_CV_pf_AdTop
import Theorems.hex_70.hex_40.Thm_PositivityTheory_Rg_BcB_CV_pf_ClassVanish
import Theorems.hex_55.hex_75.Thm_PositivityTheory_Rg_BcB_CV_pf_CutInt
import Theorems.hex_30.hex_38.Thm_PositivityTheory_Rg_BcB_CV_pf_FamAt
import Theorems.hex_70.hex_6e.Thm_PositivityTheory_Rg_BcB_CV_pf_Glob1
import Theorems.hex_7a.hex_69.Thm_PositivityTheory_Rg_BcB_CV_pf_Glob2
import Theorems.hex_32.hex_38.Thm_PositivityTheory_Rg_BcB_CV_pf_LocTor
import Theorems.hex_ba.hex_36.Thm_PositivityTheory_Rg_BcB_CV_pf_OneVanish
import Theorems.hex_44.hex_ef.Thm_PositivityTheory_Rg_BcB_CV_pf_Ploc
import Theorems.hex_aa.hex_5d.Thm_PositivityTheory_Rg_BcB_CV_pf_QAdd
import Theorems.hex_bf.hex_86.Thm_PositivityTheory_Rg_BcB_CV_pf_QInt
import Theorems.hex_7b.hex_77.Thm_PositivityTheory_Rg_BcB_CV_pf_QMap
import Theorems.hex_b3.hex_16.Thm_PositivityTheory_Rg_BcB_CV_pf_QProd
import Theorems.hex_7b.hex_a7.Thm_PositivityTheory_Rg_BcB_CV_pf_TwoVanish
import Theorems.hex_22.hex_81.Thm_PositivityTheory_Rg_BcB_CV_pf_Vfun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV
namespace PositivityTheory.Rg.BcB.CV
theorem _root_.solution (hNormEq : PositivityTheory.Rg.BcB.D4.NormEq) (hQuotProd : PositivityTheory.Rg.BcB.D4.QuotProd) (hChainSum : PositivityTheory.Rg.BcB.ChainSum) (hRatDisc : PositivityTheory.Rg.BcB.D4.RatDisc) (hLocVanish : PositivityTheory.Rg.BcB.LocVanish) (hLocProper : PositivityTheory.Rg.BcB.D4.LocProper) (hLocFlag : PositivityTheory.Rg.BcB.D4.LocFlag) (hDegBdd : PositivityTheory.Rg.BcB.DegBdd) (hKerFin : PositivityTheory.Rg.BcB.D4.KerFin) (hMahler : PositivityTheory.Rg.BcB.Mahler) (hSplitAt : PositivityTheory.Rg.BcB.D4.SplitAt) (hNonEllFlag : PositivityTheory.Rg.BcB.D4.NonEllFlag) (hSplitAt2 : PositivityTheory.Rg.BcB.D4.SplitAt2) (hPairParam : PositivityTheory.Rg.BcB.D4.PairParam) (hTorusChar : PositivityTheory.Rg.BcB.D4.TorusChar) (hChiGam : PositivityTheory.Rg.BcB.D4.ChiGam) (hQuotStage : PositivityTheory.Rg.BcB.D4.QuotStage) (hSizeBasic : PositivityTheory.Rg.BcB.SizeBasic) :
    PositivityTheory.Rg.BcB.ClassVanish :=
  have hQMap : QMap := pf_QMap hNormEq
  have hQInt : QInt := pf_QInt
  have hQAdd : QAdd := pf_QAdd
  have hQProd : QProd := pf_QProd hQuotProd hQMap
  have hVfun : Vfun := pf_Vfun hChainSum hRatDisc hNormEq hQInt hQAdd
  have hLocTor : LocTor := pf_LocTor
  have hOneVanish : OneVanish := pf_OneVanish hLocVanish hLocProper hLocTor hQInt hQAdd
  have hTwoVanish : TwoVanish := pf_TwoVanish hLocVanish hLocProper hLocTor hQInt hQAdd hQProd hOneVanish
  have hPloc : Ploc := pf_Ploc
  have hFamAt : FamAt := pf_FamAt hLocFlag hPloc
  have hAdTop : AdTop := pf_AdTop hDegBdd hRatDisc
  have hCutInt : CutInt := pf_CutInt hKerFin hMahler hQInt hAdTop
  have hGlob1 : Glob1 := pf_Glob1 hSplitAt hNonEllFlag hLocVanish hLocTor hQMap hQProd hPloc hAdTop
  have hGlob2 : Glob2 := pf_Glob2 hSplitAt2 hLocTor hQMap hQProd hTwoVanish hPloc hFamAt hAdTop
  pf_ClassVanish hPairParam hTorusChar hChiGam hQuotStage hRatDisc hSizeBasic hQAdd hVfun hAdTop hCutInt hGlob1 hGlob2
end PositivityTheory.Rg.BcB.CV
