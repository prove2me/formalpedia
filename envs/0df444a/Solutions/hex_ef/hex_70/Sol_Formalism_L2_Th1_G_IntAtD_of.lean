-- Prove2me | solution 1 for Formalism.L2.Th1.G.IntAtD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:21:02.09144+00:00
-- url     : https://prove2.me/submissions/9fee41f4-0885-4d39-8bf5-9c183f8bc41b

import Definitions.hex_8a.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementS
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_63.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ConstantCoeffCMulSqSum
import Theorems.hex_fa.hex_84.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_constantCoeff_phSum
import Theorems.hex_ed.hex_58.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_constantCoeff_C_mul_sqSum
import Theorems.hex_6c.hex_07.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_tensor_four_mul
import Theorems.hex_55.hex_e7.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_tensor_four_exp_quadratic
import Theorems.hex_bb.hex_4c.Thm_Formalism_L2_Th1_G_PairedSquareConstantCoefficients_phIso_cong
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_0a.hex_45.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_intMv_mul
import Theorems.hex_d0.hex_f9.Thm_Formalism_L2_Th1_C_lGSubgroup
import Theorems.hex_2b.hex_e9.Thm_Formalism_L2_Th1_C_mvExp_add
import Theorems.hex_3d.hex_f0.Thm_Formalism_L2_Th1_C_mvExp_mul_neg
import Theorems.hex_bf.hex_07.Thm_Formalism_L2_Th1_C_mvExp_neg
import Theorems.hex_2a.hex_fb.Thm_Formalism_L2_Th1_G_jets_fourth_holds
import Theorems.hex_20.hex_9e.Thm_Formalism_L2_Th1_G_jets_in_norm_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open PairedSquareConstantCoefficients
namespace Formalism.L2.Th1.G
theorem _root_.solution (hO : ShapeOrth) : IntAtD := by
  intro K _ _ _ l linv ph d hF hl h1 hS O _ _ τ hE hB hN hA n m _ _ _ w hw δ hδ Th G hG hTh
  set R := unitBall K with hR
  set c : Fin 4 × n → K := fun a => τ (w a.2) with hc
  set s : K := jet l ph 2 / 2 with hs

  have hcong : Cong R (phIso τ l linv ph δ) (phSum c ph) :=
    phIso_cong R hF h1 τ hE hB hN hA (fun a : Fin 4 × n => w a.2) δ hδ
  have hneg : LG R (-(phIso τ l linv ph δ - phSum c ph)) := (lGSubgroup K R _).2.2 _ hcong
  have hP0 : MvPowerSeries.constantCoeff (-(phSum c ph)) = 0 := by
    rw [map_neg, constantCoeff_phSum c hF.2.2, neg_zero]
  have hexp : mvExp (-(phIso τ l linv ph δ)) =
      mvExp (-(phSum c ph)) * mvExp (-(phIso τ l linv ph δ - phSum c ph)) := by
    rw [← mvExp_add hP0 hneg.1]
    congr 1
    ring
  have hG' : IntMv R (mvExp (-(phIso τ l linv ph δ - phSum c ph)) * G) := IntegralMvPolynomialLemmas.intMv_mul hneg.2 hG
  have hcn : ∀ a, ‖c a‖ ≤ 1 := by
    intro a
    have := hB (w a.2) (hw a.2) 1
    have h2 : binom (τ (w a.2)) 1 = τ (w a.2) := by simp [binom]
    rw [h2] at this
    exact this
  obtain ⟨J4, hJ4, hJ4e⟩ := hO K l linv ph d hF.1 hl hF.2.2 hS (Fin 4 × n) c hcn _ hG'
  rw [← mul_assoc, ← hexp, ← hTh] at hJ4e

  have hq0 := constantCoeff_C_mul_sqSum s (fun j => τ (w j))
  have hq40 := constantCoeff_C_mul_sqSum s c
  refine ⟨mvExp (MvPowerSeries.C s * sqSum (fun j => τ (w j))) * Th, ?_, ?_⟩
  · rw [jets_in_norm_holds K n]
    refine jets_fourth_holds K R n _ ?_ ?_
    · intro x hx
      have hx' : ‖x‖ ^ 4 ≤ 1 := by rw [← norm_pow]; exact hx
      exact pow_le_one_iff_of_nonneg (norm_nonneg x) (by norm_num) |>.1 hx'
    · rw [tensor_four_mul, tensor_four_exp_quadratic, hJ4e, ← mul_assoc, mvExp_mul_neg hq40, one_mul]
      exact (jets_in_norm_holds K _ J4).1 hJ4
  · rw [← mul_assoc, mvExp_neg hq0, one_mul]
end Formalism.L2.Th1.G
