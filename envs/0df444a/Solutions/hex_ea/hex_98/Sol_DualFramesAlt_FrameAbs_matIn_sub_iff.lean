-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.matIn_sub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:02.110058+00:00
-- url     : https://prove2.me/submissions/a3d4cb78-a054-4e96-bacd-4d35513dc0e1

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {I J : Ideal A} {X Y : Matrix (Fin d) (Fin d) A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution : MatIn I (X - Y) ↔ X.map (Ideal.Quotient.mk I) = Y.map (Ideal.Quotient.mk I) := by
  constructor
  · intro h
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq]
    exact h i j
  · intro h i j
    have := congr_fun (congr_fun h i) j
    rw [Matrix.map_apply, Matrix.map_apply, Ideal.Quotient.eq] at this
    exact this
end DualFramesAlt.FrameAbs
