-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.derivative_vacuum_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:06:59.346778+00:00
-- url     : https://prove2.me/submissions/fba94cfd-4c80-42df-b163-4670755b1d82

import Definitions.hex_29.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DerivativeVacuumDilations
import Definitions.hex_6b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousGramX
import Definitions.hex_ef.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GroupPart
import Definitions.hex_09.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DerivativeVacuumSection
import Theorems.hex_72.hex_13.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_derivative_vacuum_of_parts
import Theorems.hex_57.hex_38.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_gaussPart
import Theorems.hex_90.hex_98.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_groupPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : DerivativeVacuumDilations := DF.derivative_vacuum_of_parts DF.gaussPart DF.groupPart
end PositivityTheory.Rg.Sw.AbsSt
