-- Prove2me | Theorems.hex_0c.hex_49.Thm_Formalism_L2_Pj_latW_rank
-- name    : Formalism.L2.Pj.latW_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:32:06.564409+00:00
-- url     : https://prove2.me/theorems/0c49f7f3-be16-4236-8b7d-79d092844c79
-- title:
--   Pj: lat W rank
-- statement:
--   The Pj construction uses the lat W rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostRank.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostRank.lean#L81-L86

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_ee.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypes
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions nonZeroDivisors

theorem Formalism.L2.Pj.latW_rank (D : D7) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) :
    Module.finrank (𝓞 D.host.E) (latW D j) = (D.R.sigW j).1 + (D.R.sigW j).2 := by sorry
