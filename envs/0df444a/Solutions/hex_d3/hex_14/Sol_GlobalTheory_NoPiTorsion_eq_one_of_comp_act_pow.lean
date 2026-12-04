-- Prove2me | solution 1 for GlobalTheory.NoPiTorsion.eq_one_of_comp_act_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:27:51.725924+00:00
-- url     : https://prove2.me/submissions/a267a76c-d6dd-4c25-b8b4-9319e5d3565b

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_dd.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsAbelianVarietyOfNoTorsion
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_f9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardKerIntegralCombinationEndoLePowStatement
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsAbelianVarietyOfNoPiTorsion
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory CategoryTheory.Hom.group
open GlobalTheory GlobalTheory.NoPiTorsion
variable {E : Type} [Field E] [NumberField E] {k : Type} [Field k] {A : Over (Sp k)} [GrpObj A]
namespace GlobalTheory.NoPiTorsion
theorem _root_.solution (act : OAct (𝓞 E) A) (π : 𝓞 E)
    (htor : ∀ x : 𝟙_ (Over (Sp k)) ⟶ A, x ≫ act.act π = 1 → x = 1) (m : ℕ) :
    ∀ y : 𝟙_ (Over (Sp k)) ⟶ A, y ≫ act.act (π ^ m) = 1 → y = 1 := by
  induction m with
  | zero => intro y hy; rwa [pow_zero, act.one, Category.comp_id] at hy
  | succ m ih =>
    intro y hy
    rw [pow_succ, act.mul, ← Category.assoc] at hy
    exact ih y (htor _ hy)
end GlobalTheory.NoPiTorsion
