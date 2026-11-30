-- Prove2me | solution 1 for GlobalTheory.VeryAmpleCharts.locus_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:45:27.167543+00:00
-- url     : https://prove2.me/submissions/fc973d23-8536-42aa-927b-5981b0251bf6

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Theorems.hex_2f.hex_43.Thm_GlobalTheory_VeryAmpleCharts_gs_move
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {X Y : Scheme.{0}} (L : LB X) (N : ℕ) {u : Y ⟶ X} {ψ : X ⟶ Y} (hψ : ψ ≫ u = 𝟙 X)
namespace GlobalTheory.VeryAmpleCharts
theorem _root_.solution (hL : L.IsLB) (s : (tens L N u).Sec) :
    Out.nonzeroLocus (move L N hψ s) = ψ ⁻¹ᵁ Out.nonzeroLocus s := by
  ext y
  refine (mem_nonzeroLocus _ y).trans (Iff.trans ⟨fun ⟨k, hk, u⟩ => ?_, fun ⟨j, hj, u⟩ => ?_⟩
    (mem_nonzeroLocus _ (ψ y)).symm)
  · have h₁ := chart_le L N hψ k hk
    rw [gs_move L N hψ s k y hk, gs_stalkMap ψ y _ h₁] at u
    exact ⟨_, h₁, (isUnit_map_iff (ψ.stalkMap y).hom _).1 u⟩
  · obtain ⟨i, hi⟩ := exists_chart hL y
    have hk : y ∈ (lbPow L N).U (fun _ => i) := Set.mem_iInter.2 fun _ => hi
    have h₁ := chart_le L N hψ _ hk
    refine ⟨_, hk, ?_⟩
    rw [gs_move L N hψ s _ y hk]
    have e := sec_trans s ψ y hj h₁
    exact isUnit_of_mul_isUnit_right
      ((congrArg IsUnit ((gs_stalkMap ψ y _ hj _).symm.trans e)).mp (u.map _))
end GlobalTheory.VeryAmpleCharts
