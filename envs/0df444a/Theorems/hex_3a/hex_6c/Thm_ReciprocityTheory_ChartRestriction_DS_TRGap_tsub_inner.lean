-- Prove2me | Theorems.hex_3a.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tsub_inner
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.tsub_inner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:19.394627+00:00
-- url     : https://prove2.me/theorems/3a6c820a-e37c-552b-874a-3752b4276068
-- title:
--   TRGap: tsub inner
-- statement:
--   The TRGap construction uses the tsub inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L121-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TsubValInjective.lean#L121-L121

import Definitions.hex_71.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ProdModeCharExp
import Definitions.hex_4f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TsubValInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {S : Submodule ℂ (TensorProduct ℂ M (Fock n))}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.tsub_inner (x y : TSub S) : inner ℂ x y = tform (tsubVal S x) (tsubVal S y) := by sorry
