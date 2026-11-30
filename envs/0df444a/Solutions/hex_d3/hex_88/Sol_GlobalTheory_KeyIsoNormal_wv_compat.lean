-- Prove2me | solution 1 for GlobalTheory.KeyIsoNormal.wv_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:03:50.313055+00:00
-- url     : https://prove2.me/submissions/83a331a5-7257-40e8-8c48-da0632a09316

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Theorems.hex_31.hex_28.Thm_GlobalTheory_KeyIsoNormal_gm_eq_toStalk
import Theorems.hex_b0.hex_bc.Thm_GlobalTheory_KeyIsoNormal_gw_eq_toStalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.KeyIsoNormal
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.KeyIsoNormal
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : PGen w) (y : Sp ℂ ⟶ X') {j j' : L.ι} {k k' : L'.ι}
    (hj : F (y pt) ∈ L.U j) (hj' : F (y pt) ∈ L.U j') (hk : y pt ∈ L'.U k) (hk' : y pt ∈ L'.U k') :
    wv w y j k * valAt' y (L'.U k ⊓ L'.U k') (L'.g k k').val =
      valAt' (y ≫ F) (L.U j ⊓ L.U j') (L.g j j').val * wv w y j' k' := by
  apply toStalk.injective
  rw [map_mul, map_mul, ← gw_eq_toStalk w y hj hk, ← gw_eq_toStalk w y hj' hk',
    ← gm_eq_toStalk y (L'.U k ⊓ L'.U k') ⟨hk, hk'⟩, ← gm_eq_toStalk (y ≫ F) (L.U j ⊓ L.U j') ⟨hj, hj'⟩,
    hw _ y pt j j' k k' hj hj' hk hk', ← Units.val_mul, ← Units.val_mul, mul_right_comm, inv_mul_cancel_right]
end GlobalTheory.KeyIsoNormal
