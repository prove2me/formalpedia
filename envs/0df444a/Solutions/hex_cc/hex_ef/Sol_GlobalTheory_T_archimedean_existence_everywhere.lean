-- Prove2me | solution 1 for GlobalTheory.T.archimedean_existence_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:11:18.283573+00:00
-- url     : https://prove2.me/submissions/8e38aaa9-ae88-4891-885b-a75bc2a95986

import Mathlib
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhere
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_4d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanExistenceEverywhereStatement
import Theorems.hex_57.hex_60.Thm_GlobalTheory_FlatCore_archEx_always


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Always fun U x => ArchEx U x := by
  first | exact @GlobalTheory.FlatCore.archEx_always | exact GlobalTheory.FlatCore.archEx_always | (intros; apply GlobalTheory.FlatCore.archEx_always <;> assumption)
end _root_.GlobalTheory.T
