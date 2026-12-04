-- Prove2me | solution 1 for GlobalTheory.PowMatrixLinear.row_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:02.39257+00:00
-- url     : https://prove2.me/submissions/d7761404-6346-45ee-a992-9ad1e267fd6f

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusProj
import Definitions.hex_55.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OLinearMatrixOfUnifPow
import Theorems.hex_14.hex_d5.Thm_GlobalTheory_PowMatrixLinear_comp_prod
import Theorems.hex_f2.hex_21.Thm_GlobalTheory_PowMatrixLinear_prod_comp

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
open GlobalTheory
open GlobalTheory.PowMatrixLinear
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
namespace GlobalTheory.PowMatrixLinear
theorem _root_.solution {M N M' N' : C} [MonObj M] [IsCommMonObj M] [MonObj N] [IsCommMonObj N]
    {j : ℕ} (p : Fin j → (M' ⟶ M)) (r : Fin j → (N' ⟶ N)) (q : M ⟶ N) (hq : IsMonHom q)
    (q' : M' ⟶ N') (hpr : ∀ l, q' ≫ r l = p l ≫ q) (a : Fin j → (M ⟶ M)) (b : Fin j → (N ⟶ N))
    (hab : ∀ l, a l ≫ q = q ≫ b l) (m : M' ⟶ M') (n : N' ⟶ N') (i : Fin j)
    (hm : m ≫ p i = ∏ l, p l ≫ a l) (hn : n ≫ r i = ∏ l, r l ≫ b l) :
    (m ≫ q') ≫ r i = (q' ≫ n) ≫ r i := by
  rw [Category.assoc, Category.assoc, hpr, hn, ← Category.assoc, hm, prod_comp, comp_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Category.assoc, hab, ← Category.assoc, ← hpr, Category.assoc]
end GlobalTheory.PowMatrixLinear
