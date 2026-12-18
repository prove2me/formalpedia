-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F0.archimedean_existence_of_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T11:34:06.34112+00:00
-- url     : https://prove2.me/submissions/dae5bcf5-4c4b-43f1-855b-1a7b97e8d6ce

import Definitions.hex_0d.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_CasInfOfIm
import Definitions.hex_e5.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_LefschetzHolds
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EllFormula2J
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfFiniteInputs
import Definitions.hex_5e.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchTop
import Theorems.hex_c9.hex_ef.Thm_PositivityTheory_RgBcC_lefschetz_holds
import Theorems.hex_71.hex_c8.Thm_PositivityTheory_Rg_BcB_CV_ellFormula2J
import Theorems.hex_be.hex_b1.Thm_PositivityTheory_Rg_BcB_E1_growthJ_of_ell
import Theorems.hex_02.hex_c6.Thm_PositivityTheory_Rg_BcB_F_F0_archEx_of
import Theorems.hex_41.hex_03.Thm_PositivityTheory_Rg_BcB_G8_lefschetz_pair_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
namespace PositivityTheory.Rg.BcB.F.F0
theorem _root_.solution (hC : PositivityTheory.Rg.BcB.CG.CompatEx) (hV : PositivityTheory.Rg.BcB.CG.VCBridge) (hK : PositivityTheory.RgBcC.KerEx) :
    PositivityTheory.Rg.BcB.F.ArchEx :=
  archEx_of (PositivityTheory.Rg.BcB.E1.growthJ_of_ell PositivityTheory.Rg.BcB.CV.ellFormula2J) hC PositivityTheory.RgBcC.lefschetz_holds hV
    PositivityTheory.Rg.BcB.G8.lefschetz_pair_holds hK
end PositivityTheory.Rg.BcB.F.F0
