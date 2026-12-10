-- Prove2me | solution 1 for GlobalTheory.T.limit_twist_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:37.480431+00:00
-- url     : https://prove2.me/submissions/9f433f0c-342e-4f22-9a29-f84c7ec06797

import Mathlib
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBound
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_e5.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBoundStatement
import Theorems.hex_06.hex_43.Thm_GlobalTheory_CompanionTheory_TotalTrace_twBound
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.TwBound := by
  first | exact @GlobalTheory.CompanionTheory.TotalTrace.twBound | exact GlobalTheory.CompanionTheory.TotalTrace.twBound | (intros; apply GlobalTheory.CompanionTheory.TotalTrace.twBound <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
