-- Prove2me | Theorems.hex_1f.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_isPadicIntegral_sum
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:12:37.295573+00:00
-- url     : https://prove2.me/theorems/1fa02c5a-d20b-5b61-ac11-4e3d973f6679
-- title:
--   Rest C: is Padic Integral sum
-- statement:
--   The Rest C construction uses the is Padic Integral sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ThirdClauseIntegralCombination.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ThirdClauseIntegralCombination.lean#L14-L21

import Mathlib
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.isPadicIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) (h : ∀ i ∈ s, IsIntP (f i)) :
    IsIntP (∑ i ∈ s, f i) := by sorry
