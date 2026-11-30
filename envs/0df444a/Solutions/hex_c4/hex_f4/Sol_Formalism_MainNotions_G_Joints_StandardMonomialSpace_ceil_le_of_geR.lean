-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.ceil_le_of_geR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:10.92799+00:00
-- url     : https://prove2.me/submissions/341b202d-5f74-4a33-af50-077323af4c2f

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {v : WithTop ℤ} {t : ℝ} (h : geR v t) : ((⌈t⌉ : ℤ) : WithTop ℤ) ≤ v := by
  induction v using WithTop.recTopCoe with
  | top => exact le_top
  | coe z => exact WithTop.coe_le_coe.mpr (Int.ceil_le.mpr (h z rfl))
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
