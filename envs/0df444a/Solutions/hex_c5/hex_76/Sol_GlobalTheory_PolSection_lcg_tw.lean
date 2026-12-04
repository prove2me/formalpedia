-- Prove2me | solution 1 for GlobalTheory.PolSection.lcg_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:49:31.452165+00:00
-- url     : https://prove2.me/submissions/cb3da77e-ffaf-4a8b-8833-5a119b61b66d

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FiniteOfNotLinearIndependent
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_83.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneLeFinrankSecM
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_86.hex_da.Thm_GlobalTheory_PrimeSection_res_res
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_45.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_lcg_pull
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.PolSection
open GlobalTheory.SecGrowth
variable {X Y : Scheme.{0}} (L : LB X) (π : Y ⟶ X)
namespace GlobalTheory.PolSection
theorem _root_.solution (N t : ℤ) (j j' : Fin 1 → L.ι) :
    LB.lcg L (K := Fin 1) (fun _ => π) (fun _ => 1 + N * t) j j' =
      res (inf_le_inf (wchart_le_tw L π N t j) (wchart_le_tw L π N t j'))
        ((tw (L.pull π) (pw (L.pull π) N) t).g ((fun _ => j 0), (fun _ => j 0))
          ((fun _ => j' 0), (fun _ => j' 0))) := by
  have h := SecOn.res_tw_g (M := L.pull π) (H := pw (L.pull π) N) t (fun _ => j 0) (fun _ => j' 0)
    (fun _ => j 0) (fun _ => j' 0) (inf_le_inf (wchart_le_tw L π N t j) (wchart_le_tw L π N t j'))
    (inf_le_inf (wchart_le_unit L π j) (wchart_le_unit L π j'))
    (inf_le_inf (wchart_le_unit L π j) (wchart_le_unit L π j'))
  refine Eq.trans ?_ h.symm
  change _ = res (inf_le_inf (wchart_le_unit L π j) (wchart_le_unit L π j'))
        (LB.lcg L (K := PUnit) (fun _ => π) (fun _ => 1) (fun _ => j 0) (fun _ => j' 0)) *
      res (inf_le_inf (wchart_le_unit L π j) (wchart_le_unit L π j'))
        (LB.lcg L (K := PUnit) (fun _ => π) (fun _ => 1) (fun _ => j 0) (fun _ => j' 0) ^ N) ^ t
  rw [map_zpow, ← zpow_mul, ← zpow_one_add, LB.lcg_pull, LB.res_res, LB.lcg, Fintype.prod_unique]
  rfl
end GlobalTheory.PolSection
