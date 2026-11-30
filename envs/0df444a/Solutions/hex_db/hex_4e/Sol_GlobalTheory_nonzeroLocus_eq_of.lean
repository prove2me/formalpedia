-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:45:02.24166+00:00
-- url     : https://prove2.me/submissions/a78d57e3-638e-4c8d-a823-8ebb4a152830

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Y Y' Z : Scheme.{0}}
open LBGerm
variable {M : LB Y}
namespace GlobalTheory
theorem _root_.solution (s : M.Sec) (W : Y.Opens) (hW : ∀ y ∈ W, ∃ k, y ∈ M.U k)
    (h : ∀ (y : Y) k, y ∈ M.U k → (IsUnit (gs (𝟙 Y) y _ (s.f k)) ↔ y ∈ W)) : nonzeroLocus s = W := by
  refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨k, hk⟩ := exists_chart_of_mem_nonzeroLocus hy
    exact (h y k hk).1 ((mem_nonzeroLocus_iff_isUnit s hk).1 hy)
  · obtain ⟨k, hk⟩ := hW y hy
    exact (mem_nonzeroLocus_iff_isUnit s hk).2 ((h y k hk).2 hy)
end GlobalTheory
