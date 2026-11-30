-- Prove2me | solution 1 for GlobalTheory.T.hilbert_point_eq_of_open_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:25:09.775578+00:00
-- url     : https://prove2.me/submissions/81cbdbc2-b003-4234-a3ff-a7acc97ef1e6

import Mathlib
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointEqOfOpenCover
import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_7e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointEqOfOpenCoverStatement
import Theorems.hex_b6.hex_86.Thm_GlobalTheory_HilbGlue_HPt_ext_openCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S Z : Scheme.{0}} (z : Z ⟶ S) (r : ℕ) (Y : Scheme.{0}) (𝒰 : Y.OpenCover) (x x' : GlobalTheory.HilbGlue.HPt z r Y), (∀ i, GlobalTheory.HilbGlue.HPt.map (𝒰.f i) x = GlobalTheory.HilbGlue.HPt.map (𝒰.f i) x') → x = x' := by
  first | exact @GlobalTheory.HilbGlue.HPt.ext_openCover | exact GlobalTheory.HilbGlue.HPt.ext_openCover | (intros; apply GlobalTheory.HilbGlue.HPt.ext_openCover <;> assumption)
end _root_.GlobalTheory.T
