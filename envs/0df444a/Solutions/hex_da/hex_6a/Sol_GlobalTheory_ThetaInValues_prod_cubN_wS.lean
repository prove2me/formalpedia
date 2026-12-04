-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.prod_cubN_wS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:37:13.293022+00:00
-- url     : https://prove2.me/submissions/3b61b918-f12a-434f-a9da-f69cc9b1e24d

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_ec.hex_64.Thm_GlobalTheory_ThetaInValues_cubN_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
variable {A A' U U' : Type} [CommGroup A] [CommGroup A'] [CommGroup U] [CommGroup U'] {θ : A → A → A → U}
  {θ' : A' → A' → A' → U'} {σ : A → U} {σ' : A' → U'}
variable {O : Type} [CommRing O] (B : NumB O)
namespace GlobalTheory.ThetaInValues
theorem _root_.solution {k : ℕ} (hk : Odd k) {b : B.A} (hb : b ^ k = 1) :
    ∏ j ∈ Finset.range k, cubN B.θ k 1 b (b ^ j) * B.wS k b 1 1 = 1 := by
  have e : ∏ j ∈ Finset.range k, cubN B.θ k 1 b (b ^ j) * (cubN B.θ j 1 b b / dbl B.θ B.σ b ^ j) ^ k =
      ∏ j ∈ Finset.range k, (cubN B.θ k 1 b b / dbl B.θ B.σ b ^ k) ^ j := Finset.prod_congr rfl fun j _ => by
    rw [div_pow, div_pow, ← cubN_pow B.cub hb j, ← pow_mul, ← pow_mul, mul_comm j k, mul_div_assoc]
  have s : ∑ j ∈ Finset.range k, j = (k - 1) / 2 * k := by
    obtain ⟨l, rfl⟩ := hk
    have := Finset.sum_range_id_mul_two (2 * l + 1)
    rw [Nat.add_sub_cancel] at this ⊢
    rw [Nat.mul_div_cancel_left l two_pos]
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, s] at e
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, NumB.wS, _root_.one_mul, _root_.one_mul, div_pow,
    ← pow_mul, ← e, ← mul_div_assoc]
  exact div_self' _
end GlobalTheory.ThetaInValues
