-- Prove2me | Theorems.hex_10.hex_54.Thm_GlobalTheory_HSShort_ColNorm_csq_equiv
-- name    : GlobalTheory.HSShort.ColNorm.csq_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:58:56.24459+00:00
-- url     : https://prove2.me/theorems/1054f229-f144-5bc2-a0fd-475eba281353
-- title:
--   Col Norm: csq equiv
-- statement:
--   The Col Norm construction uses the csq equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamComplexTensorNormColumnUnitSpheresLe.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamComplexTensorNormColumnUnitSpheresLe.lean#L14-L19

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_30.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfVectorMultiplicationsMemFiltrationLattiStatement
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamComplexTensorNormColumnUnitSpheresLe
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.ColNorm

theorem GlobalTheory.HSShort.ColNorm.csq_equiv {K V : Type} [Field K] [AddCommGroup V] [Module K V] (h : HermFam K V) (σ : K →+* ℂ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (c : κ → ℂ) (v : κ → V) :
    csq h σ (fun i => c (e i)) (fun i => v (e i)) = csq h σ c v := by sorry
