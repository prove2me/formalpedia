-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.rk_partLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:47.132786+00:00
-- url     : https://prove2.me/submissions/59e584ec-c3f3-4e9d-b8c0-ad5369376c64

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_05.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_span_partLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (hL : A.LatG) (P : Matrix (Fin A.Dg) (Fin A.Dg) K) :
    Formalism.HN.rkK (A.partLat P) = finrank K (LinearMap.range P.mulVecLin) := by
  unfold Formalism.HN.rkK
  rw [A.span_partLat hL P]
end Formalism.L2.GlobalTheoryTheory.DivPassage2
