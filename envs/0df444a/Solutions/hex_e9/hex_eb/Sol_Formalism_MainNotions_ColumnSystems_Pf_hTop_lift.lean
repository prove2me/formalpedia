-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.hTop_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:48:27.899188+00:00
-- url     : https://prove2.me/submissions/5f93ccec-2eec-4520-bb35-1afeda7380e5

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
import Theorems.hex_ad.hex_88.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_nd
import Theorems.hex_94.hex_82.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_normal_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (w : O) (x : X.TT) : lift1 X O w (hTop O X x) = w • hTop O X x := by
  rw [identity_lift_normal_homog w (hTop_nd x), pow_one]
end Formalism.MainNotions.ColumnSystems.Pf
