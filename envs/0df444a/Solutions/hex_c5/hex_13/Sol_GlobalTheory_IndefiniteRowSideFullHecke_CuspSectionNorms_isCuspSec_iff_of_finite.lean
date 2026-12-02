-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms.isCuspSec_iff_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:07:30.771596+00:00
-- url     : https://prove2.me/submissions/5cc838e9-9f27-46e8-99c2-fff87cf4541a

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspSectionNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {ι : Type}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms
theorem _root_.solution [Finite ι] {X : ι → Data E r} (la : FamWt X) (F : Fn X) :
    IsCuspSec la F ↔ ∀ c, F c ∈ (X c).SS (la c) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  choose C hC using fun c => (h c).1.2
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  exact ⟨M, fun p => (hC p.1 p.2.1 p.2.2).trans (hM ⟨p.1, rfl⟩)⟩
end GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms
