-- Prove2me | solution 1 for GlobalTheory.KeyPow.gm_boxRig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:10:25.637865+00:00
-- url     : https://prove2.me/submissions/daa58659-5c8e-4606-b4a5-be4fe3d53666

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Theorems.hex_39.hex_97.Thm_GlobalTheory_KeyPow_mem_wchart_iff
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_KeyPow_eSec_pr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] {j : ℕ}
namespace GlobalTheory.KeyPow
theorem _root_.solution (p : Out.IsPowGrp H G j) (L : LB G.left) (r : LB.Gen (L.pull (eSec G))) {Z : Scheme.{0}}
    (t : Z ⟶ (𝟙_ (Over S)).left) (z : Z) (c : L.ι) (hc : eSec G (t z) ∈ L.U c) :
    gm t z _ ((Out.boxRig p L r).s (fun _ _ => c)) =
      ∏ _i : Fin j, gm t z (LB.wchart L (fun _ : PUnit => eSec G) (fun _ => c)) (r.s (fun _ => c)) := by
  have h₁ : ∀ i, (p.pr i).left (eSec H (t z)) ∈ L.U c := fun i =>
    (congrArg (fun q => q (t z) ∈ L.U c) (eSec_pr p i)).mpr hc
  have hm : t z ∈ ((Out.boxLB L p.pr).pull (eSec H)).U (fun _ _ => c) := mem_pull.2 (mem_wchart_iff.2 h₁)
  refine (map_prod _ _ (Finset.univ : Finset (Fin j))).trans (Finset.prod_congr rfl fun i _ => ?_)
  refine (gm_res t z _ hm _).trans ?_
  have hm' : t z ∈ ((L.pull (p.pr i).left).pull (eSec H)).U (fun _ _ => c) := mem_pull.2 (mem_pull.2 (h₁ i))
  refine (gm_res t z _ hm' _).trans ((gm_pull t (𝟙 _) z _ (mem_pull.2 hc) _).trans ?_)
  rw [Category.comp_id]
  rfl
end GlobalTheory.KeyPow
