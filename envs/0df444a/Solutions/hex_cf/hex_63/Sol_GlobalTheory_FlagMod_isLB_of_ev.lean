-- Prove2me | solution 1 for GlobalTheory.FlagMod.isLB_of_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:43:43.57768+00:00
-- url     : https://prove2.me/submissions/1572d99e-da00-4064-93e3-a648a5348478

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteMchartCover
import Definitions.hex_31.hex_36.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NonemptyLift
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {Z Z' : Scheme.{0}} {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod
theorem _root_.solution (L : LB Z) (hc : ⨆ i, L.U i = ⊤)
    (h : ∀ (i j k : L.ι) (S : Type) [CommRing S] (z : Sp S ⟶ Z) (hij : ⊤ ≤ z ⁻¹ᵁ (L.U i ⊓ L.U j))
      (hjk : ⊤ ≤ z ⁻¹ᵁ (L.U j ⊓ L.U k)) (hik : ⊤ ≤ z ⁻¹ᵁ (L.U i ⊓ L.U k)),
      ev z _ hij (L.g i j).val * ev z _ hjk (L.g j k).val = ev z _ hik (L.g i k).val) : L.IsLB := by
  refine ⟨hc, fun i => Units.ext (ext_ev fun S _ z hz => ?_), fun i j k => Units.ext (ext_ev fun S _ z hz => ?_)⟩
  · have hii := le_preimage_inf hz hz
    have e := h i i i S z hii hii hii
    have hu : IsUnit (ev z _ hii (L.g i i).val) := (L.g i i).isUnit.map _
    have e1 : ev z _ hii (L.g i i).val = 1 := hu.mul_left_cancel (e.trans (_root_.mul_one _).symm)
    refine (ev_res z _ hz hii _).trans (e1.trans (map_one _).symm)
  · rw [Units.val_mul, map_mul]
    exact ((congrArg₂ (· * ·) (ev_res z _ hz _ _) (ev_res z _ hz _ _)).trans
      (h i j k S z (le_preimage_mono inf_le_left hz)
        (le_preimage_mono (le_inf (inf_le_left.trans inf_le_right) inf_le_right) hz)
        (le_preimage_mono (le_inf (inf_le_left.trans inf_le_left) inf_le_right) hz))).trans (ev_res z _ hz _ _).symm
end GlobalTheory.FlagMod
