-- Prove2me | Theorems.hex_1d.hex_fd.Thm_Formalism_L2_Pj_LPb_w0K_sq
-- name    : Formalism.L2.Pj.LPb.w0K_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:50:41.857055+00:00
-- url     : https://prove2.me/theorems/1dfd12bb-e358-583d-b19d-be2dc4b4f80d
-- title:
--   LPb: w0 K sq
-- statement:
--   The LPb construction uses the w0 K sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L53-L58

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)

theorem Formalism.L2.Pj.LPb.w0K_sq : w0K D ^ 2 = w0K D - (mE D : 𝓞 D.host.K) := by sorry
