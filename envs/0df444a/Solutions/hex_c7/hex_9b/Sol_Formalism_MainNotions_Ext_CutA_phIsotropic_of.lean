-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.phIsotropic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:01.952203+00:00
-- url     : https://prove2.me/submissions/b86e52f2-0327-44d2-88f6-8a303a8e2dd4

import Definitions.hex_c9.hex_75.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CubeOfTwoIdentities
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_be.hex_af.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhIsotropicOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (HI : GramIsoEq) (D : D7) (hG : GL3r7.PhGram D) : PhIsotropic D := by
  intro p _ cc δ g hA hp n r b hb _ hiso
  have h1 := hG p cc δ g hA hp (Fin n) r b hb
  rwa [HI p g hA.2.2.2.2 (Fin n) r b hiso] at h1
end Formalism.MainNotions.Ext.CutA
