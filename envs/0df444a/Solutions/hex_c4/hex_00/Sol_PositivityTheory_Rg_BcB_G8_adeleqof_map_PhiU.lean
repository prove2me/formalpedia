-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.adeleqof_map_PhiU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:31.931645+00:00
-- url     : https://prove2.me/submissions/669930d0-b213-4679-b870-904c5a53e7ec

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_39.hex_63.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_Phi
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0f.hex_0e.Thm_PositivityTheory_Rg_BcB_G8_phiU_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
namespace PositivityTheory.Rg.BcB.G8
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    GeneralLinearGroup.map f (PhiU m R) = PhiU m S := by
  apply Units.ext
  show (PhiU m R).val.map f = (PhiU m S).val
  rw [phiU_val, phiU_val]
  exact adeleqof_map_Phi f m
end PositivityTheory.Rg.BcB.G8
