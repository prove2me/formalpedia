-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LLcv.ideal_scaling_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:28:15.507538+00:00
-- url     : https://prove2.me/submissions/bedf2448-6588-4566-a858-39764a37074c

import Definitions.hex_10.hex_6a.Def_Formalism_SizeWindowBrackets_LcvBaseChange
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Theorems.hex_1e.hex_e8.Thm_Formalism_LFunctionChainParameters_LLcv_muMin_fractional
import Theorems.hex_5b.hex_c1.Thm_Formalism_LFunctionChainParameters_LLcv_muMaxDef_fractional
import Theorems.hex_e9.hex_f3.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_idealSmul_fg
import Theorems.hex_b0.hex_01.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_muDef_fractional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LLcv
open Formalism.HN Formalism.HermitianLatticesTheory Formalism.LFunctionChainParameters.slopeLatticeData
namespace Formalism.LFunctionChainParameters.LLcv
theorem _root_.solution : Formalism.HN.IdealScale := by
  intro K V ι _ _ _ _ _ _ _ _ _ _ b X hX I hI M hM hM0
  refine ⟨idealSmul_fg I hM, muDef_fractional b X hX hM hM0 hI,
    muMaxDef_fractional b X hX hM hM0 hI, ?_⟩
  unfold muMinDef
  rw [muMin_fractional b X hX hM hM0 hI]
  ring
end Formalism.LFunctionChainParameters.LLcv
