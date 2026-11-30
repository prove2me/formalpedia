-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.infimum_kappa_le_of_rho_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:56.677501+00:00
-- url     : https://prove2.me/submissions/0254a001-54b3-41bb-90a3-0be2d3859ab5

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (X : Dat) (K : Cst) (R : RS X.p X.n') (al be : X.TT → ℕ) (κ : ℝ) (h0 : 0 ≤ κ)
    (h : RhoL R (flatW X.m al be) (X.tStar K al be) X.c4 (X.D1 K) ((1 - κ) * dL R (flatW X.m al be))) :
    X.kF K R al be ≤ κ :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨h0, h⟩
end Formalism.MainNotions.flipOneThree.Pf
