-- Prove2me | solution 1 for CoverDenseAlt.exists_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:29:06.3638+00:00
-- url     : https://prove2.me/submissions/9c24e6a5-8982-4a7a-ae31-2660be50101f

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CoverDenseAlt
variable {Z : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
namespace CoverDenseAlt
theorem _root_.solution {B : Type} [CommRing B] [IsLocalRing B] (z : Sp B ⟶ Z) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ ⊤ ≤ z ⁻¹ᵁ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (z (IsLocalRing.closedPoint B))) isOpen_univ
  exact ⟨U, hU, (Scheme.preimage_eq_top_of_closedPoint_mem (R := CommRingCat.of B) z hxU).ge⟩
end CoverDenseAlt
