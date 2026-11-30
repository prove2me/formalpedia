-- Prove2me | solution 1 for Formalism.MainNotions.Ext.phEven_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:42.834182+00:00
-- url     : https://prove2.me/submissions/4d5d59d2-2b50-4abe-a0ea-0cbc6b1a8f5d

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_cc.hex_57.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TransInvOf
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
import Definitions.hex_1e.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhEvenOf
import Theorems.hex_39.hex_f8.Thm_P2M_Formalism_MainNotions_Ext_delta_ne__c0600b96aa8f
import Theorems.hex_81.hex_6b.Thm_Formalism_MainNotions_Ext_lamOf_lat
import Theorems.hex_f4.hex_d4.Thm_Formalism_MainNotions_Ext_sigmaStarEx_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.Ext
theorem _root_.solution (HI : IdealLattice) (HP : PhEvenG) (D : D7) : GL3Theta.phEven D := by
  intro p hp cc δ g hAt ha1 ha3
  obtain ⟨hcurve, _, hδ, hLam, hOk⟩ := hAt
  have hδ0 : δ ≠ 0 := delta_ne' HI D cc hcurve.1 δ hδ
  obtain ⟨w₁, w₂, hw, hlat⟩ := lamOf_lat HI D cc hcurve.1 δ hδ0

  have hodd : ∀ z, sgStar g.abelian₂ (-z) = -sgStar g.abelian₂ z := by
    rw [hLam, hlat]
    have hspec := Classical.epsilon_spec (sigmaStarEx_holds w₁ w₂ hw)
    exact hspec.2.2.1
  exact HP p g hOk hodd ha1 ha3
end Formalism.MainNotions.Ext
