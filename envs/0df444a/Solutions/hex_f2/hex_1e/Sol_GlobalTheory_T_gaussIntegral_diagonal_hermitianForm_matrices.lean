-- Prove2me | solution 1 for GlobalTheory.T.gaussIntegral_diagonal_hermitianForm_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:42:12.814774+00:00
-- url     : https://prove2.me/submissions/831cca37-7835-4fa4-b24a-92d054d797e5

import Mathlib
import Definitions.hex_f3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatrices
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_66.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatricesStatement
import Theorems.hex_47.hex_bc.Thm_GlobalTheory_KSp_hasGauss_diag_norm
import Theorems.hex_e3.hex_f9.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_IsRecip_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (E : Type) [Field E] [Algebra F E] [TopologicalSpace E] [IsModuleTopology F E] (c : E →ₐ[F] E) (δ : E) (hE : IsQuad c δ) (α : Type) [Fintype α] [DecidableEq α] (ν : Type) [Fintype ν] [DecidableEq ν] (ψ : AddChar F ℂ) (hψ : Continuous ψ) (_ : ∀ t, ‖ψ t‖ = 1) (_ : ψ ≠ 1) [MeasurableSpace (Matrix α ν E)] [BorelSpace (Matrix α ν E)] (μ : Measure (Matrix α ν E)) [μ.IsAddHaarMeasure], ∃ g : ℂ, ∀ t : α → ν → Fˣ, HasGauss μ (fun x => ψ (∑ i, ∑ j, (t i j : F) * Algebra.norm F (x i j))) (g * ∏ i, ∏ j, (sgn E (t i j) * ((nabs F (t i j))⁻¹ : ℝ))) := by
  first | exact @GlobalTheory.KSp.hasGauss_diag_norm | exact GlobalTheory.KSp.hasGauss_diag_norm | (intros; apply GlobalTheory.KSp.hasGauss_diag_norm <;> assumption)
end _root_.GlobalTheory.T
