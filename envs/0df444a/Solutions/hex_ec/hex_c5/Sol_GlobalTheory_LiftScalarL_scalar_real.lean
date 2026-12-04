-- Prove2me | solution 1 for GlobalTheory.LiftScalarL.scalar_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:46:31.942986+00:00
-- url     : https://prove2.me/submissions/060ee743-89e2-40c4-91d7-fb70776c561e

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockNormMinorProductDeltaAtEmbeddingPosStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2a.hex_19.Thm_GlobalTheory_AdelicScalar_scalar_of_form
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] (th : X →ₗ[ℂ] Y) (U : Submodule ℂ Y) (hU : U ≠ ⊥)
    (a : ℝ) (ha : 0 < a) (L : ℂ) (hL : L ≠ 0)
    (h : ∀ y ∈ U, ∀ y', inner ℂ (LinearMap.adjoint th y) (LinearMap.adjoint th y') = a * L * inner ℂ y y') :
    ∃ z : ℝ, 0 < z ∧ L = z ∧ ∀ y ∈ U, th (LinearMap.adjoint th y) = ((a * z : ℝ) : ℂ) • y := by
  have h1 := scalar_of_form th U hU _ h
  have h2 : ‖(a : ℂ) * L‖ = a * ‖L‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [h2] at h1
  refine ⟨‖L‖, norm_pos_iff.2 hL, ?_, h1⟩
  obtain ⟨y, hy, h0⟩ := (Submodule.ne_bot_iff _).1 hU
  have h3 := h y hy y
  rw [LinearMap.adjoint_inner_right, h1 y hy, inner_smul_left, Complex.conj_ofReal] at h3
  have h4 := mul_right_cancel₀ (inner_self_ne_zero.2 h0) h3
  push_cast at h4
  exact (mul_left_cancel₀ (by exact_mod_cast ha.ne') h4).symm
end GlobalTheory.LiftScalarL
