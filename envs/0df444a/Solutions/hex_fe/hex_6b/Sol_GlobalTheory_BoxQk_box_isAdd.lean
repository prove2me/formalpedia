-- Prove2me | solution 1 for GlobalTheory.BoxQk.box_isAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:41:56.276259+00:00
-- url     : https://prove2.me/submissions/7407dab2-fa58-457e-890b-c848448bf283

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_f8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RatioTrans
import Definitions.hex_73.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxMaps
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_BoxQk_pt_ext
import Theorems.hex_c6.hex_39.Thm_P2M_GlobalTheory_BoxQk_th_box__9f7f80851931
import Theorems.hex_75.hex_8f.Thm_GlobalTheory_BoxQk_box_val
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_BoxQk_alg_mul
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxQk
open GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxQk
theorem _root_.solution (hG : GlobalFnsSt) {g₁' g₂' g₃' : GtPtF D' F} {g₁ g₂ g₃ : Fin j → GtPtF D F}
    (h₁ : IsBoxGtF pD F g₁' g₁) (h₂ : IsBoxGtF pD F g₂' g₂) (h₃ : IsBoxGtF pD F g₃' g₃)
    (ha : ∀ i, (g₁ i).IsAdd (g₂ i) (g₃ i)) : g₁'.IsAdd g₂' g₃' := by
  have hb : g₃'.b = g₁'.b * g₂'.b := pt_ext pD fun i => by
    haveI := pD.pw.hom i
    rw [h₃.1, ((isAdd_iff _ _ _).1 (ha i)).1, MonObj.mul_comp, h₁.1, h₂.1]
  refine (isAdd_iff _ _ _).2 ⟨hb, fun χ y J' hJ' => ?_⟩
  obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
  have e := th_box' pD hJ hJ' hG (cP D' _ χ) g₁'.b g₂'.b
  rw [← hb] at e
  refine alg_mul (box_val pD hJ hJ' h₁ χ) (box_val pD hJ hJ' h₂ χ) (box_val pD hJ hJ' h₃ χ) e ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [cPoint_pr, h₁.1, h₂.1]
  exact ((isAdd_iff _ _ _).1 (ha i)).2 _ y J hJ
end GlobalTheory.BoxQk
