-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.charTable_det_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:52:53.686131+00:00
-- url     : https://prove2.me/submissions/0d81664f-5baf-4580-a625-57edf5bafb96

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrderPSquaredExtremalColength
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
namespace GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
theorem _root_.solution {C : Type} [Field C] (p : ℕ) [Fact p.Prime] (v : Valuation C NNReal)
    (e : ZMod p ≃ AddChar (ZMod p) C) :
    v (Matrix.of fun x j : ZMod p => e j x).det ^ 2 = v (p : C) ^ p := by
  set D : Matrix (ZMod p) (ZMod p) C := Matrix.of fun x j : ZMod p => e j x with hD
  set D' : Matrix (ZMod p) (ZMod p) C := Matrix.of fun j y : ZMod p => e j (-y) with hD'
  have hmul : D' * D = (p : C) • (1 : Matrix (ZMod p) (ZMod p) C) := by
    ext i j
    simp only [hD, hD', Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have h1 : ∀ x, e i (-x) * e j x = (e j * (e i)⁻¹) x := by
      intro x
      rw [AddChar.mul_apply, AddChar.inv_apply, mul_comm]
    simp only [h1]
    by_cases hij : i = j
    · subst hij
      simp [ZMod.card]
    · have h2 : e j * (e i)⁻¹ ≠ 1 := by
        intro h
        exact hij (e.injective (mul_inv_eq_one.1 h).symm)
      rw [AddChar.sum_eq_zero_of_ne_one h2]
      simp [hij]
  have hdet : D'.det * D.det = (p : C) ^ p := by
    rw [← Matrix.det_mul, hmul, Matrix.det_smul, Matrix.det_one, _root_.mul_one, ZMod.card]
  have hperm : D' = (D.transpose).submatrix id (Equiv.neg (ZMod p)) := by
    ext j y
    simp [hD, hD']
  have hv' : v D'.det = v D.det := by
    rw [hperm, Matrix.det_permute', Matrix.det_transpose, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.neg (ZMod p))) with h | h <;> simp [h]
  have h3 := congrArg v hdet
  rw [map_mul, map_pow, hv'] at h3
  rw [sq]
  exact h3
end GlobalTheory.CompanionTheory.Ar.GR.OrdSplit
