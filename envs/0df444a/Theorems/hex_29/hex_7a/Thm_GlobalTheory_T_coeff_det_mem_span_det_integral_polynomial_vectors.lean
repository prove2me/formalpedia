-- Prove2me | Theorems.hex_29.hex_7a.Thm_GlobalTheory_T_coeff_det_mem_span_det_integral_polynomial_vectors
-- name    : GlobalTheory.T.coeff_det_mem_span_det_integral_polynomial_vectors
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:57:08.732137+00:00
-- url     : https://prove2.me/theorems/297a23c4-fa07-543a-9282-ef55d61d8825
-- title:
--   T: coeff det mem span det integral polynomial vectors
-- statement:
--   The T construction uses the coeff det mem span det integral polynomial vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffDetMemSpanDetIntegralPolynomialVectorsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffDetMemSpanDetIntegralPolynomialVectorsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffDetMemSpanDetIntegralPolynomialVectors
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_9d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffDetMemSpanDetIntegralPolynomialVectorsStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_det_mem_span_det_integral_polynomial_vectors : ∀ (F V : Type) [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] (M : Submodule (𝓞 F) V) (d : ℕ) (b : Module.Basis (Fin d) F V) (τ : Type) (P : Matrix (Fin d) (Fin d) (MvPolynomial τ F)), (∀ k m, ∑ i, coeff m (P i k) • b i ∈ M) → ∀ m, coeff m P.det ∈ Submodule.span (𝓞 F) {y | ∃ v : Fin d → V, (∀ i, v i ∈ M) ∧ y = b.det v} := by sorry
