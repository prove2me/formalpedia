-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.MatIn.exists_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:50:14.593571+00:00
-- url     : https://prove2.me/submissions/da216b8a-38c0-43b4-99d5-cd90cebfbb60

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
namespace MatIn
theorem _root_.solution {p : A} (h : MatIn (Ideal.span {p}) X) :
    ∃ K : Matrix (Fin d) (Fin d) A, X = p • K := by
  choose K hK using fun i j => Ideal.mem_span_singleton'.mp (h i j)
  refine ⟨Matrix.of K, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact (hK i j).symm.trans (mul_comm _ _)
end MatIn
end DualFramesAlt.FrameAbs
