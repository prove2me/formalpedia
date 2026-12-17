-- Prove2me | solution 1 for CrystallinePoints.Pd.surjAll_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:25:05.360196+00:00
-- url     : https://prove2.me/submissions/35b197fd-9d93-4d07-b746-6a31407fb703

import Mathlib
import Definitions.hex_66.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MkEqZeroOfTriv
import Definitions.hex_fe.hex_e1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EpsRedSurjective
import Definitions.hex_14.hex_f0.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MemSupOfPullP
import Definitions.hex_8b.hex_ef.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_Pull2ChernClassEqZero
import Definitions.hex_b5.hex_a5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_PerfectRing
import Definitions.hex_7f.hex_38.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_ResSurjD
import Definitions.hex_4f.hex_8c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CrystallineDeRham
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamStructureToFree
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidOfFreeOfCrystallineDeRham
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_PoincareDeRhamDualityOfCube
import Theorems.hex_41.hex_9d.Thm_CrystallinePoints_Pd_additive_eps
import Theorems.hex_2b.hex_bb.Thm_CrystallinePoints_Pd_exists_isE
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_f5.hex_6e.Thm_P2M_CrystallinePoints_Pd_surj_of_isDual__d3fa181af41d
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_52.hex_e6.Thm_P2M_CrystallinePoints_Pd_resSurj__6fcfd87a9354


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
namespace CrystallinePoints.Pd
theorem _root_.solution (hC : CubeTheorem) (hF : AbelianDeRham.Free) (hH : AbelianDeRham.Hodge)
    (hB : AbelianDeRham.BaseChange) (hD : DualAbelianScheme) : SurjAll := by
  intro R _ A _ g hA hg
  obtain ⟨E, hE⟩ := exists_isE
  obtain ⟨B, _, P, hA', hd, h₁, h₂⟩ := hD (Sp R) A hA
  exact surj_of_isDual' hE h₁ (fun hM a b ↦ additive_eps hC hA hA' h₁ hM a b) P2M_CrystallinePoints_Pd_resSurj__6fcfd87a9354 hF hH hB hA hg hA' (hd g hg)
    h₂.additive
end CrystallinePoints.Pd
