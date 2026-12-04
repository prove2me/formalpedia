-- Prove2me | solution 1 for GlobalTheory.PositivityModel.not_hasNonzeroSec_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:22:16.212266+00:00
-- url     : https://prove2.me/submissions/980b033c-1515-4fff-9198-79734415ecf6

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
namespace GlobalTheory.PositivityModel
theorem _root_.solution [IsEmpty X] : ¬ HasNonzeroSec L := by
  rintro ⟨s, hs⟩
  refine hs (DVR.SecOps.sec_ext fun i => ?_)
  have : L.U i = ⊥ := by ext x; exact isEmptyElim x
  have : Subsingleton Γ(X, L.U i) := by rw [this]; infer_instance
  exact Subsingleton.elim _ _
end GlobalTheory.PositivityModel
