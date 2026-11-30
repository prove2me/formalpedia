-- Prove2me | Theorems.hex_26.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_normOne_ideal_pow
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.normOne_ideal_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:27:25.490347+00:00
-- url     : https://prove2.me/theorems/26d5b66a-a227-5286-99b0-d433c6ee8963
-- title:
--   CU: norm One ideal pow
-- statement:
--   The CU construction uses the norm One ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L167-L169

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.normOne_ideal_pow {𝔞 : IdE D} (ha : N1 D 𝔞) (k : ℕ) : N1 D (𝔞 ^ k) := by sorry
