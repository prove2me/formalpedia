-- Prove2me | solution 1 for Formalism.MainNotions.Ext.card_Tau_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:48:30.641567+00:00
-- url     : https://prove2.me/submissions/c26ae3a5-4776-4ba7-a1b7-2d0a3661cf59

import Definitions.hex_7d.hex_99.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TraceSum
import Definitions.hex_ca.hex_ed.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_InducedCmType
import Definitions.hex_de.hex_42.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LemmaTwoThreeOfSiegelBound
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLetters
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_0c.hex_a4.Thm_Formalism_HC_HostRaw_finrank_K
import Theorems.hex_f2.hex_08.Thm_Formalism_MainNotions_Ext_finrank_K
import Theorems.hex_26.hex_76.Thm_Formalism_MainNotions_StandardLattice_finrank_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : D7) : Fintype.card D.what₂.Tau = Module.finrank D.host.K D.host.E := by
  have h1 := Module.finrank_mul_finrank ℚ D.host.K D.host.E
  rw [Formalism.MainNotions.Ext.finrank_K D.host, Formalism.MainNotions.StandardLattice.finrank_host D] at h1
  rw [D.what₂.card_Tau]
  omega
end Formalism.MainNotions.Ext
