-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.two_nsmul_pull_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:54:56.865863+00:00
-- url     : https://prove2.me/submissions/a8941215-7de7-4078-a75c-f678db19a974

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_ff.hex_d7.Thm_GlobalTheory_EndOnTorsion_lam_self
import Theorems.hex_77.hex_17.Thm_GlobalTheory_EndOnTorsion_lam_rosati
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {K : Type} [Field K] (P : PolAV (Sp K))
variable {O : Type} [Ring O] [StarRing O] (ρ : P.OAct O)
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution (hm : MulPullSt) (b : O) :
    2 • pull (ρ.act b).left (cls P.L P.isLB) = lam (cls P.L P.isLB) (𝟙 P.A) (ρ.act (star b * b)) := by
  rw [← map_nsmul, ← lam_self P hm, pull_lam, ρ.map_mul, ← lam_rosati P (ρ.rosati b), Category.comp_id,
    Category.id_comp]
end GlobalTheory.EndOnTorsion
