-- Prove2me | Theorems.hex_32.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_okc_of
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.okc_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:09:17.677054+00:00
-- url     : https://prove2.me/theorems/329ffcf0-7811-5765-b6fe-430ecefa81dc
-- title:
--   AR: okc of
-- statement:
--   The AR construction uses the okc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L85-L86

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_df.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterionSecond
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
import Theorems.hex_a2.hex_f6.Thm_UpperTheory_Reformulated_B_IntegralClosureCriterionSecond_okc_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.okc_of (u : 𝓞 D.host.K) : OKc D (D.host.φ₀ ((u : D.host.K) : D.host.E)) := by sorry
