-- Prove2me | Theorems.hex_0b.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_coe_conjO
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.coe_conjO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:32.80641+00:00
-- url     : https://prove2.me/theorems/0bccf655-d2c3-5eda-896b-73302d120ad4
-- title:
--   CU: coe conj O
-- statement:
--   The CU construction uses the coe conj O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PLinkThIndep.lean#L83-L83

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.coe_conjO (r : 𝓞 D.host.E) : ((conjO D r : 𝓞 D.host.E) : D.host.E) = D.host.conj r := by sorry
