-- Prove2me | Theorems.hex_45.hex_5b.Thm_GlobalTheory_HCParam_Transposable_smul
-- name    : GlobalTheory.HCParam.Transposable.smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:44:34.898541+00:00
-- url     : https://prove2.me/theorems/455b9a11-0033-5f20-a578-ac97de4dbd6f
-- title:
--   Transposable: smul
-- statement:
--   The Transposable construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEllipticReproducingTestFunctionLaplacian.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEllipticReproducingTestFunctionLaplacian.lean#L57-L65

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_84.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySolutiStatement
import Definitions.hex_ec.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticReproducingTestFunctionLaplacian
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_c4.hex_fc.Thm_GlobalTheory_OneRep_Repr_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HCParam
variable {E : Type} [Field E] [NumberField E] {a : ℕ} (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure]

theorem GlobalTheory.HCParam.Transposable.smul {T : (Lie E a → ℂ) → Lie E a → ℂ} (hT : Transposable ν T) (c : ℂ) :
    Transposable ν (fun G => c • T G) := by sorry
