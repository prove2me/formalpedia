-- Prove2me | Theorems.hex_1f.hex_d7.Thm_GlobalTheory_CMEquiv_res_apply
-- name    : GlobalTheory.CMEquiv.res_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:51.000206+00:00
-- url     : https://prove2.me/theorems/1fd76ea1-fce7-5706-b41b-a6a96fcea66e
-- title:
--   CMEquiv: res apply
-- statement:
--   The CMEquiv construction uses the res apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeRealEmbeddingEquiv.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeRealEmbeddingEquiv.lean#L20-L21

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeRealEmbeddingEquiv
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_58.hex_35.Thm_GlobalTheory_SheafLES_res_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
noncomputable section
open GlobalTheory GlobalTheory.CMEquiv
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CMEquiv.res_apply (σ : E →+* ℂ) (x : FR E) : ((res σ x : ℝ) : ℂ) = σ (x : E) := by sorry
