-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf.finrank_real_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:54:24.920499+00:00
-- url     : https://prove2.me/submissions/cfe45b8c-c15f-4d2f-8e76-d41315525a9a

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_NontrivInfPf
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
attribute [local instance] FractionRing.liftAlgebra
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf
namespace PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (h : Subsingleton (InfinitePlace E)) :
    Module.finrank ℚ (maximalRealSubfield E) = 1 := by
  have hc : Fintype.card (InfinitePlace E) = 1 :=
    le_antisymm (Fintype.card_le_one_iff_subsingleton.2 h) Fintype.card_pos
  rw [← IsCMField.card_infinitePlace_eq_card_infinitePlace] at hc
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (maximalRealSubfield E)
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank (maximalRealSubfield E)
  have h3 := IsTotallyReal.nrComplexPlaces_eq_zero (maximalRealSubfield E)
  omega
end PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf
