-- Prove2me | Theorems.hex_43.hex_6b.Thm_Formalism_L2_Pj_LPb_phiK_inj
-- name    : Formalism.L2.Pj.LPb.phiK_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:29:22.722266+00:00
-- url     : https://prove2.me/theorems/436b502a-2097-5985-8a07-5ecb7132dbef
-- title:
--   LPb: phi K inj
-- statement:
--   The LPb construction uses the phi K inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L48-L51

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

theorem Formalism.L2.Pj.LPb.phiK_inj : Function.Injective (phiK D) := by sorry
