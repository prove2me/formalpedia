-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.locPow_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:47.9317+00:00
-- url     : https://prove2.me/submissions/02033177-260b-475d-8255-1d8bf2350ecd

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_42.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_inWjRg_pow
import Theorems.hex_28.hex_11.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Div_of
import Theorems.hex_62.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Ord_of
import Theorems.hex_78.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Res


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
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT) (j0 : Fin (numSeg X.TT))
    (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')) (hg : IsGLW g)
    (hne : ratPlane X.p X.n' 1 g ≠ ratPlane X.p X.n' 1 1) (n : ℕ) :
    InWjRg X.p X.n' O S.w 1 (hhLetters X.TT) g (locR O X j0 ^ n) n := by
  have := inWjRg_pow (loc4Ord_of (loc4Div_of loc4Res) X O S hS hD h2 j0 g hg hne) n
  rwa [mul_one] at this
end Formalism.MainNotions.ColumnSystems.Pf
