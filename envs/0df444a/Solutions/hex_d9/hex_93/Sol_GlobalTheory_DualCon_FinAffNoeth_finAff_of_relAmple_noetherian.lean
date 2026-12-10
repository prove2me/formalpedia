-- Prove2me | solution 1 for GlobalTheory.DualCon.FinAffNoeth.finAff_of_relAmple_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:18:50.194379+00:00
-- url     : https://prove2.me/submissions/c21a4d0d-13b4-4d6c-8dcf-fee8a5db06d6

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecializesMinimal
import Definitions.hex_18.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSetsInAffineOpenAbelianSchemeRelAmple
import Theorems.hex_55.hex_34.Thm_GlobalTheory_DualCon_FinAffAmple_finAff_of_relAmple
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon GlobalTheory.DualCon.FinAffNoeth
namespace GlobalTheory.DualCon.FinAffNoeth
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left), L.IsLB → Out.RelAmple A L → FinAff A.left := by
  intro R _ _ A _ hA L hL hR
  exact GlobalTheory.DualCon.FinAffAmple.finAff_of_relAmple R A hA L hL hR
end GlobalTheory.DualCon.FinAffNoeth
