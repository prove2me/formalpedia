-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Densx.densEq_of_pieces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:47.878591+00:00
-- url     : https://prove2.me/submissions/daf30a09-6920-4da1-be10-c668a1c0626d

import Definitions.hex_80.hex_91.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_Bridge
import Definitions.hex_a2.hex_fa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_Induct
import Definitions.hex_f3.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_IsomC
import Definitions.hex_9b.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_ScaleC
import Definitions.hex_3f.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SmulIndicatorMass
import Definitions.hex_a7.hex_a6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_NotRep
import Definitions.hex_06.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_MassGoodEq
import Definitions.hex_77.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_DensEqOfPieces
import Theorems.hex_ae.hex_4b.Thm_PositivityTheory_SiegelWeilFormula_Densx_densEq_of_C
import Theorems.hex_c7.hex_87.Thm_PositivityTheory_SiegelWeilFormula_Densx_isomC
import Theorems.hex_fb.hex_21.Thm_PositivityTheory_SiegelWeilFormula_Densx_massCAll_of
import Theorems.hex_ec.hex_e0.Thm_PositivityTheory_SiegelWeilFormula_Densx_notRepC_of
import Theorems.hex_0e.hex_cf.Thm_PositivityTheory_SiegelWeilFormula_Densx_scaleC
import Theorems.hex_eb.hex_38.Thm_PositivityTheory_SiegelWeilFormula_Densx_stepC_of
import Theorems.hex_54.hex_e3.Thm_PositivityTheory_SiegelWeilFormula_Densx_swMeasCAll_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
namespace PositivityTheory.SiegelWeilFormula.Densx
theorem _root_.solution (hE1 : PositivityTheory.PfSWUS.HMass.OneVecBinary) (hE2 : PositivityTheory.PfSWUS.HMass.OneVecBinaryMass)
    (hB : PositivityTheory.PfSWUS.HMass.SchwartzDensInf) (hBase : BaseOne) (hO : MassOne) : PositivityTheory.SiegelWeilFormula.Gen.DensEq :=
  densEq_of_C hB (swMeasCAll_of hBase isomC scaleC (stepC_of hE1 (massCAll_of hE2 hO))
    (notRepC_of hE1 (massCAll_of hE2 hO)))
end PositivityTheory.SiegelWeilFormula.Densx
