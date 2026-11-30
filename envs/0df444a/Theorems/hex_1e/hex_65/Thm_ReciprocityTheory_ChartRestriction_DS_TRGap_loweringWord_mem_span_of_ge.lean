-- Prove2me | Theorems.hex_1e.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_loweringWord_mem_span_of_ge
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.loweringWord_mem_span_of_ge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:23:42.718564+00:00
-- url     : https://prove2.me/theorems/1e65389c-d635-5afc-baed-330445a8c61d
-- title:
--   TRGap: lowering Word mem span of ge
-- statement:
--   The TRGap construction uses the lowering Word mem span of ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LoweringSpanDiagStable.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LoweringSpanDiagStable.lean#L67-L72

import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool} {A : Fin n → Fin n → Module.End ℂ X}
variable (hK : ∀ a b c d, ε a = ε b → ε c = ε d →
  A a b * A c d - A c d * A a b = (if b = c then A a d else 0) - (if d = a then A c b else 0))
include hK

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.loweringWord_mem_span_of_ge {μ : Fin n → ℝ} {y : X} (hy : ∀ a, A a a y = (μ a : ℂ) • y)
    {l : List (Fin n × Fin n)} (hl : ∀ p ∈ l, IsKLow ε p) {a b : Fin n} (hab : b ≤ a) (hε : ε a = ε b) :
    A a b (lowWord A y l) ∈ kLowSpan ε A y := by sorry
