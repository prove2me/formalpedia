-- Prove2me | solution 1 for GlobalTheory.SectionRingIso.mem_iff_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:59:41.976886+00:00
-- url     : https://prove2.me/submissions/215c8828-cf35-437b-8aaa-d7c1c8be559b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Theorems.hex_95.hex_33.Thm_GlobalTheory_SectionRingIso_stalkMap_gs
import Theorems.hex_a8.hex_3d.Thm_GlobalTheory_SectionRingIso_mem_ch
import Theorems.hex_77.hex_72.Thm_GlobalTheory_SectionRingIso_vl_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SectionRingIso
theorem _root_.solution {L : LB Y} {n : ℕ} (s : H0 L n) (r : Z ⟶ Y) (z : Z) {j : Fin 1 → L.ι}
    (hj : r z ∈ L.U (j 0)) : r z ∈ nonzeroLocus s ↔ IsUnit (vl s r z j) := by
  have hjc : r z ∈ ch L j := mem_ch.2 hj
  have key : vl s r z j = (r.stalkMap z).hom (vl s (𝟙 Y) (r z) j) := by
    have e := stalkMap_gs r (𝟙 Y) z (ch L j) hjc (s.f j)
    erw [Category.comp_id] at e
    exact e.symm
  rw [mem_nonzeroLocus, key, isUnit_map_iff]
  constructor
  · rintro ⟨k, hk, hu⟩
    have e := vl_trans s (𝟙 Y) (r z) (mem_ch.1 hk) hj
    have hu' : IsUnit (vl s (𝟙 Y) (r z) k) := hu
    rw [e] at hu'
    exact (IsUnit.mul_iff.1 hu').2
  · intro hu
    exact ⟨j, hjc, hu⟩
end GlobalTheory.SectionRingIso
