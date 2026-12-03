-- Prove2me | solution 1 for GlobalTheory.ExpansionValueZero.exists_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:52.75903+00:00
-- url     : https://prove2.me/submissions/fa07d332-615b-4c43-9d4e-b33ce9a02419

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Theorems.hex_ce.hex_90.Thm_GlobalTheory_ExpansionValueZero_exists_coeff
import Theorems.hex_8a.hex_8b.Thm_GlobalTheory_ExpansionValueZero_formEq_zero
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.ExpansionValueZero
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] (I : Ideal R)
namespace GlobalTheory.ExpansionValueZero
theorem _root_.solution (D : DegPre R) (k : ℕ) (α : D.X) (g : D.SecB k α) :
    ∃ a : R, ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp R) (z : Z) (J), Good D.P.L z J →
      sval g (r ≫ eSec D.P.A) z J = cst r z a * (val (L := D.P.L) D.rig r z J ^ k).val := by
  obtain ⟨a, ha⟩ := exists_coeff (A := R) D.P.isLB g (eSec D.P.A) (GeneratorPullback.powGen D.P.L _ _ D.rig k)
    (powGen_isGen _ _ _ _ D.rig_gen k) (formEq_zero D k α)
  exact ⟨a, fun Z r z J hJ => (ha Z r z J hJ).trans (by rw [val_pow])⟩
end GlobalTheory.ExpansionValueZero
