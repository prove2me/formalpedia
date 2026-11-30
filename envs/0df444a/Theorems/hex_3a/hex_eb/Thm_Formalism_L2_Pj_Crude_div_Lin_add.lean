-- Prove2me | Theorems.hex_3a.hex_eb.Thm_Formalism_L2_Pj_Crude_div_Lin_add
-- name    : Formalism.L2.Pj.Crude.div_Lin_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:37:49.421487+00:00
-- url     : https://prove2.me/theorems/3aeb7d99-d03c-4de8-b76d-e2c1d4916dff
-- title:
--   Crude: div Lin add
-- statement:
--   The Crude construction uses the div Lin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeDiv.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CrudeDiv.lean#L13-L15

import Definitions.hex_52.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeBase
import Definitions.hex_ad.hex_73.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.Crude
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {k : Type} [CommRing k] {d n : ℕ}

theorem Formalism.L2.Pj.Crude.div_Lin_add (b : Fin n) (v : Fin d → k) (f g : PS k n d) :
    Lin b v (f + g) = Lin b v f + Lin b v g := by sorry
