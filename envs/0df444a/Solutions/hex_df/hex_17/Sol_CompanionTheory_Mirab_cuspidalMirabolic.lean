-- Prove2me | solution 1 for CompanionTheory.Mirab.cuspidalMirabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:21:04.428703+00:00
-- url     : https://prove2.me/submissions/fbcc447b-53b5-480b-98aa-971a3758e63b

import Definitions.hex_87.hex_3b.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalRestrictsToInduced
import Mathlib
import Definitions.hex_7d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleTransportRep
import Definitions.hex_a6.hex_90.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_CuspidalMirabolic
import Theorems.hex_11.hex_fb.Thm_CompanionTheory_Mirab_Restr_cuspidalRestrictsToInduced
import Theorems.hex_c8.hex_5f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__cuspidalExists_holds_d33b9521d3a6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Mirab
namespace CompanionTheory.Mirab
theorem _root_.solution : GlobalTheory.Published.CuspidalMirabolic :=
  ⟨GlobalTheory.CompanionTheory.Hypotheses₂.cuspidalExists_holds, CompanionTheory.Mirab.Restr.cuspidalRestrictsToInduced⟩
end CompanionTheory.Mirab
