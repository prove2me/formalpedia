-- Prove2me | solution 1 for GlobalTheory.ThetaPowOrder.iter_sval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:28:36.905136+00:00
-- url     : https://prove2.me/submissions/f5605a87-30db-4647-8cb6-99cfe7769262

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_9d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGrpActIterateEqOfPowEqOne
import Theorems.hex_21.hex_22.Thm_GlobalTheory_ThetaPowOrder_translT_one
import Theorems.hex_9d.hex_4a.Thm_GlobalTheory_ThetaPowOrder_translT_comp_left
import Theorems.hex_da.hex_9c.Thm_GlobalTheory_ThetaPowOrder_act_sval
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaPowOrder
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable {A}
namespace GlobalTheory.ThetaPowOrder
theorem _root_.solution {L : LB A.left} {k : ℤ} {T : Over S} {θ : ThetaGrp A L k T} {n : ℕ}
    (t : Fin (n + 1) → LB.Sec (LPow A L k T)) (ht : ∀ i : Fin n, IsActOf A L k θ (t i.castSucc) (t i.succ))
    {Z : Scheme.{0}} (z : Z) {J : (Z ⟶ A.left) → L.ι} (hJ : Good L z J) (m : ℕ) (hm : m < n + 1)
    (r : Z ⟶ (T ⊗ A).left) :
    sval (L := L) (t ⟨m, hm⟩) r z J =
      (∏ i ∈ Finset.range m, val (L := L) θ.φ (r ≫ (translT A (θ.pt ^ i)).left) z J).val *
        sval (L := L) (t 0) (r ≫ (translT A (θ.pt ^ m)).left) z J := by
  induction m generalizing r with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Units.val_one, _root_.one_mul, pow_zero, translT_one,
      Over.id_left, Category.comp_id]
    rfl
  | succ m ih =>
    have hm' : m < n + 1 := by omega
    have hact : sval (L := L) (t ⟨m + 1, hm⟩) r z J =
        (val (L := L) θ.φ r z J).val * sval (L := L) (t ⟨m, hm'⟩) (r ≫ (translT A θ.pt).left) z J :=
      act_sval (ht ⟨m, by omega⟩) r z hJ
    rw [hact, ih hm' (r ≫ (translT A θ.pt).left)]
    simp only [Category.assoc, translT_comp_left, Finset.prod_range_succ', pow_zero, translT_one, Over.id_left,
      Category.comp_id, Units.val_mul]
    ring
end GlobalTheory.ThetaPowOrder
