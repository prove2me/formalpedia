-- Prove2me | Theorems.hex_30.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_AR_okc_conj
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.okc_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:29:27.837249+00:00
-- url     : https://prove2.me/theorems/309a1cd2-972e-55ca-a659-df0f9790f8fd
-- title:
--   AR: okc conj
-- statement:
--   The AR construction uses the okc conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L261-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PHfArith.lean#L261-L264

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_df.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralClosureCriterionSecond
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
variable (D : D7)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.AR.okc_conj {z : ℂ} (hz : OKc D z) : OKc D (starRingEnd ℂ z) := by sorry
