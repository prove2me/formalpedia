-- Prove2me | Theorems.hex_37.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_coe_intO
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.coe_intO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:10:43.981093+00:00
-- url     : https://prove2.me/theorems/3794a44d-f499-47cf-8f15-7b1a48a70c47
-- title:
--   CS: coe int O
-- statement:
--   The CS construction uses the coe int O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L551-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L551-L555

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.coe_intO (D : D7) (n : ℤ) :
    ((((n : 𝓞 D.host.K) : D.host.K)) : D.host.E) = (n : D.host.E) := by sorry
