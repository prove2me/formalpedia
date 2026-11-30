-- Prove2me | solution 1 for GlobalTheory.HalfTranslate.genVal_double
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:37:32.606132+00:00
-- url     : https://prove2.me/submissions/a4ceed62-f44a-4790-8726-7569e89a3a05

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevel
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_9a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriod
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_HalfTranslate_isLift_double
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_13.hex_01.Thm_GlobalTheory_FrameValue_IsLift_le_iff
import Theorems.hex_83.hex_1d.Thm_GlobalTheory_FrameValue_differentiable_genVal
import Theorems.hex_5b.hex_88.Thm_GlobalTheory_FrameValue_le_wchart_chartAt
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_68.hex_3f.Thm_GlobalTheory_entire_apply_eq_of_periodic_of_span_real
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.HalfTranslate
open Matrix Complex
open FrameValue
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.HalfTranslate
theorem _root_.solution (hL : L.IsLB) {mu : LB.Gen (LB.LinComb L (K := Fin 2) ![((𝟙 A) ^ 2).left, 𝟙 A.left] ![1, -4])}
    (hmu : mu.IsGen) (h : ∀ l ∈ u.Λ, ∀ z, ∃ e : ℂ, (∀ i, ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i → u.fr i z = e * u.fr i (z + l)) ∧
      ∀ i, ⊤ ≤ (u.ex (z + z)).left ⁻¹ᵁ L.U i → u.fr i (z + z) = e ^ 4 * u.fr i (z + l + (z + l))) (z : Fin g → ℂ) :
    genVal u hL mu (u.ex z).left ![z + z, z] = genVal u hL mu (u.ex 0).left ![0 + 0, 0] := by
  have hd := differentiable_genVal (u := u) hL hmu (𝟙 A.left) (q := fun z : Fin g → ℂ => z) differentiable_id
    (z := fun z => ![z + z, z]) (fun k => by fin_cases k <;> simp <;> fun_prop)
    (fun w => by rw [Category.comp_id]; exact isLift_double u w)
  simp only [Category.comp_id] at hd
  refine entire_apply_eq_of_periodic_of_span_real hd u.full (fun z l hl => ?_) z 0
  obtain ⟨e, h1, h2⟩ := h l hl z
  have hj := ((isLift_double u z).le_iff _).1 (le_wchart_chartAt hL _ (u.ex z).left)
  have h3 := h1 _ (hj 1)
  have h4 := h2 _ (hj 0)
  have he : e ≠ 0 := fun h0 => u.fr_ne _ _ (hj 1) (h3.trans (by rw [h0, zero_mul]))
  rw [CubeValues.ex_add_period u z l hl, genVal, genVal, genValIn, genValIn]
  congr 1
  simp only [frameProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4 ⊢
  rw [h3, h4, mul_zpow, mul_zpow, zpow_one, zpow_one, _root_.mul_mul_mul_comm, ← zpow_natCast e, ← zpow_add₀ he]
  norm_num
end GlobalTheory.HalfTranslate
