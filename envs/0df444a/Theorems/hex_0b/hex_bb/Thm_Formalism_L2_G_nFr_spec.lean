-- Prove2me | Theorems.hex_0b.hex_bb.Thm_Formalism_L2_G_nFr_spec
-- name    : Formalism.L2.G.nFr_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:40:43.722478+00:00
-- url     : https://prove2.me/theorems/0bbb17cd-74b2-5015-8753-4c479a1c854c
-- title:
--   G: n Fr spec
-- statement:
--   The G construction uses the n Fr spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/LocPackC.lean#L15-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/LocPackC.lean#L15-L38

import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_2c.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_FillInstRecEqWj
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_c9.hex_4b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_LocPackC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar

theorem Formalism.L2.G.nFr_spec (D : D7) {T p : ℕ} (hg : GIdx D.host T p) : 2 ≤ nFr D p ∧ Even (nFr D p) := by sorry
