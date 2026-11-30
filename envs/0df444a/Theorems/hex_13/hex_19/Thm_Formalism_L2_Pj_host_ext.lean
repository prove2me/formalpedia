-- Prove2me | Theorems.hex_13.hex_19.Thm_Formalism_L2_Pj_host_ext
-- name    : Formalism.L2.Pj.host_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:50.901332+00:00
-- url     : https://prove2.me/theorems/1319f3c6-19e8-56a5-95b9-99d0c9c81e4a
-- title:
--   Pj: host ext
-- statement:
--   The Pj construction uses the host ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L16-L29

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem Formalism.L2.Pj.host_ext {H H' : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (hd : H.d = H'.d) (hrt : H.rt = H'.rt)
    (hrt0 : H.rt0 = H'.rt0) : H = H' := by sorry
