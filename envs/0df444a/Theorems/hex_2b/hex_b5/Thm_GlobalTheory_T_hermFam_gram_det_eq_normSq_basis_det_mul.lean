-- Prove2me | Theorems.hex_2b.hex_b5.Thm_GlobalTheory_T_hermFam_gram_det_eq_normSq_basis_det_mul
-- name    : GlobalTheory.T.hermFam_gram_det_eq_normSq_basis_det_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:57:51.361781+00:00
-- url     : https://prove2.me/theorems/2bb50d9c-d3bf-51f6-b4ff-a023f2d69d30
-- title:
--   T: herm Fam gram det eq norm Sq basis det mul
-- statement:
--   The T construction uses the herm Fam gram det eq norm Sq basis det mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamGramDetEqNormSqBasisDetMulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamGramDetEqNormSqBasisDetMulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_75.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramDetEqNormSqBasisDetMul
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_c3.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramDetEqNormSqBasisDetMulStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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

theorem GlobalTheory.T.hermFam_gram_det_eq_normSq_basis_det_mul : ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] (nm : HermFam F V) (σ : F →+* ℂ) (d : ℕ) (b : Module.Basis (Fin d) F V) (v : Fin d → V), (nm.gram σ v).det = ((Complex.normSq (σ (b.det v)) : ℝ) : ℂ) * (nm.gram σ ⇑b).det := by sorry
