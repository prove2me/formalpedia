-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.span_pow_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:25.422108+00:00
-- url     : https://prove2.me/submissions/5bce9413-5a67-4ce8-8e0f-8cf976ce8c4d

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
theorem _root_.solution (π : A) {m n : ℕ} (h : m ≤ n) :
    Ideal.span {π ^ n} ≤ Ideal.span ({π ^ m} : Set A) :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π h)
end DualFramesAlt.FrameAbs
