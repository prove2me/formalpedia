-- Prove2me | Theorems.hex_2d.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_integralMv_C
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.integralMv_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:25.048944+00:00
-- url     : https://prove2.me/theorems/2d9adff6-106a-5e25-9684-253af4c10d2e
-- title:
--   Rest C: integral Mv C
-- statement:
--   The Rest C construction uses the integral Mv C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ThirdClauseIntegralCombination.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ThirdClauseIntegralCombination.lean#L33-L46

import Mathlib
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.integralMv_C {c : ℂ_[p]} (hc : IsIntP c) :
    IntegralMv (algebraMap ℂ_[p] (MvPowerSeries σ ℂ_[p]) c) := by sorry
