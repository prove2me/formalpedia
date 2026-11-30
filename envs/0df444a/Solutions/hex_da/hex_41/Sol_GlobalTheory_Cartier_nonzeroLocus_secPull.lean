-- Prove2me | solution 1 for GlobalTheory.Cartier.nonzeroLocus_secPull
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:09:01.732351+00:00
-- url     : https://prove2.me/submissions/ca738270-f605-4ebe-a0b7-cf7446db6fac

import Mathlib
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen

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
open GlobalTheory GlobalTheory.Cartier
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.Cartier
theorem _root_.solution {L : LB X} (s : L.Sec) (φ : Y ⟶ X) :
    Out.nonzeroLocus (secPull s φ) = φ ⁻¹ᵁ Out.nonzeroLocus s := by
  have key : ∀ j : PUnit → L.ι, Y.basicOpen ((secPull s φ).f j) = φ ⁻¹ᵁ X.basicOpen (s.f (j ⟨⟩)) := by
    intro j
    refine (Y.basicOpen_res _ (homOfLE (pull_U L φ j).le).op).trans ?_
    rw [Scheme.preimage_basicOpen]
    exact inf_eq_right.2 ((Y.basicOpen_le _).trans (pull_U L φ j).ge)
  ext y
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Opens.mem_iSup.1 h
    exact Opens.mem_iSup.2 ⟨j ⟨⟩, (key j).le hj⟩
  · intro h
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show φ y ∈ Out.nonzeroLocus s from h)
    exact Opens.mem_iSup.2 ⟨fun _ => i, (key fun _ => i).ge hi⟩
end GlobalTheory.Cartier
