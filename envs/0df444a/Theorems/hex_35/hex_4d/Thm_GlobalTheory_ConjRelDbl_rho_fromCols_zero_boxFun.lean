-- Prove2me | Theorems.hex_35.hex_4d.Thm_GlobalTheory_ConjRelDbl_rho_fromCols_zero_boxFun
-- name    : GlobalTheory.ConjRelDbl.rho_fromCols_zero_boxFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:37:59.448763+00:00
-- url     : https://prove2.me/theorems/354d3b5f-f134-54bf-8885-7d83f2b714e5
-- title:
--   Conj Rel Dbl: rho from Cols zero box Fun
-- statement:
--   The Conj Rel Dbl construction uses the rho from Cols zero box Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionGaussian.lean#L37-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverseStatement
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactorStatement
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleConjFunctionalStatement
import Definitions.hex_39.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGaussian
import Theorems.hex_5c.hex_f2.Thm_GlobalTheory_DblEval_conjLin_apply
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConjRelDbl
open GlobalTheory.DblEval (conjLin conjLin_apply)
variable {R : Type} [CommRing R] [Invertible (2 : R)]

theorem GlobalTheory.ConjRelDbl.rho_fromCols_zero_boxFun {E : Type} [CommRing E] [Algebra R E] (c : E →ₐ[R] E) (ξ : E) {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (JA : Matrix α α E) (JB : Matrix β β E) {κ : Type} [Fintype κ]
    (d : Darboux (symp c ξ JA JB) κ) (dd : Darboux (symp c ξ JA (dbl JB)) (κ ⊕ κ)) (h : IsDblCoord c ξ JA JB d dd)
    (ψ : AddChar R ℂ) (w : Matrix α β E) (φ₁ φ₂ : (κ → R) → ℂ) :
    dd.rho ψ (Matrix.fromCols 0 w) (boxFun φ₁ φ₂) = boxFun φ₁ (d.rho ψ⁻¹ w φ₂) := by sorry
