-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isQuasicoherent_reesTarget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:11:20.938059+00:00
-- url     : https://prove2.me/submissions/f4abc5d0-2b95-4bcb-900e-cb6138934ce0

import Mathlib
import Definitions.hex_62.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesRing
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
import Theorems.hex_a7.hex_7d.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback_reesPr
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback
import Theorems.hex_89.hex_01.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_isAffineHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} [X.Over (Spec (.of A))]
  (F : X.Modules)
variable {I F}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hF : IsCoherent F) : (reesTarget I F).IsQuasicoherent := by
  have := (isCoherent_pullback (reesPolyMap I X) (isCoherent_pullback_reesPr hF)).1
  exact isQuasicoherent_pushforward_of_isAffineHom _ _
end GroundTheory.Arith.SchemeCoh
