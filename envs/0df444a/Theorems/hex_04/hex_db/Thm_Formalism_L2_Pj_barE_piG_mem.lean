-- Prove2me | Theorems.hex_04.hex_db.Thm_Formalism_L2_Pj_barE_piG_mem
-- name    : Formalism.L2.Pj.barE_piG_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:10.851947+00:00
-- url     : https://prove2.me/theorems/04db11c8-8c89-46db-9177-1d12eb917f79
-- title:
--   Pj: bar E pi G mem
-- statement:
--   The Pj construction uses the bar E pi G mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L108-L119

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}

theorem Formalism.L2.Pj.barE_piG_mem (EX : ErrX D) (i : Fin 2) : ((barE D (EX.piG i) : 𝓞 D.host.E) : D.host.E) ∈ D.host.K := by sorry
