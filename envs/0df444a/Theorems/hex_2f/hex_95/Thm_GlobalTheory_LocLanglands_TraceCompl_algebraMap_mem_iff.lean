-- Prove2me | Theorems.hex_2f.hex_95.Thm_GlobalTheory_LocLanglands_TraceCompl_algebraMap_mem_iff
-- name    : GlobalTheory.LocLanglands.TraceCompl.algebraMap_mem_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:58:57.918015+00:00
-- url     : https://prove2.me/theorems/2f95e90d-b46c-50b2-9ea8-97565af95808
-- title:
--   Trace Compl: algebra Map mem iff
-- statement:
--   The Trace Compl construction uses the algebra Map mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalTraceCompletion.lean#L35-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalTraceCompletion.lean#L35-L72

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_1a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalTraceCompletion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.TraceCompl
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.LocLanglands.TraceCompl.algebraMap_mem_iff {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 K)} (h : IsPlaceOver A v)
    (x : K) : algebraMap K Ω x ∈ A ↔ v.valuation K x ≤ 1 := by sorry
