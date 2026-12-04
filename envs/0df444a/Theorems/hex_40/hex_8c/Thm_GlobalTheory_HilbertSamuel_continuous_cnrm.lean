-- Prove2me | Theorems.hex_40.hex_8c.Thm_GlobalTheory_HilbertSamuel_continuous_cnrm
-- name    : GlobalTheory.HilbertSamuel.continuous_cnrm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:24:40.724105+00:00
-- url     : https://prove2.me/theorems/408c6fe9-810f-52cf-a963-623cb6aa932d
-- title:
--   Hilbert Samuel: continuous cnrm
-- statement:
--   The Hilbert Samuel construction uses the continuous cnrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean#L33-L36

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
import Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ChowHt GlobalTheory.HermTools
open GlobalTheory GlobalTheory.HilbertSamuel

theorem GlobalTheory.HilbertSamuel.continuous_cnrm {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] (h : HermFam K V)
    (σ : K →+* ℂ) (v : ι → V) : Continuous fun c => cnrm h σ c v := by sorry
