-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.twConc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:10:40.616865+00:00
-- url     : https://prove2.me/submissions/03d3eacf-1c55-42a8-913f-dd0df60dce75

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_10.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTwConc
import Theorems.hex_1a.hex_6b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_space_twT
import Theorems.hex_3a.hex_29.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_good_twT
import Theorems.hex_e8.hex_c6.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_pos_twT
import Theorems.hex_c6.hex_14.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg
import Theorems.hex_8f.hex_db.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_apply
import Theorems.hex_dc.hex_d6.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_equiv
import Theorems.hex_62.hex_49.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_mem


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin GlobalTheory.SmGL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
open TwistConcentration
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
theorem _root_.solution : TwConc := by
  intro E _ _ _ N U z hz hU φ _ hc
  obtain ⟨t, T, ht, hpos, hTe, hTm, hT0⟩ := hc
  refine ⟨twT z t, ParabolicProjection.twMap N z T, good_twT hz t ht, pos_twT z t hpos, ParabolicProjection.twMap_equiv hU.1 hTe, fun ψ hψ => ?_, ?_⟩
  · rw [space_twT]
    exact ParabolicProjection.twMap_mem hTm ψ hψ
  · rw [ParabolicProjection.twMap_apply, ParabolicProjection.mulChi_absC_neg]
    exact (LinearEquiv.map_ne_zero_iff _).2 hT0
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
