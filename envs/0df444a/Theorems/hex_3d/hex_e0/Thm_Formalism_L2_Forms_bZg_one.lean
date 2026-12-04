-- Prove2me | Theorems.hex_3d.hex_e0.Thm_Formalism_L2_Forms_bZg_one
-- name    : Formalism.L2.Forms.bZg_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:07:59.094677+00:00
-- url     : https://prove2.me/theorems/3de0a091-03fa-5da3-813c-b4367235b241
-- title:
--   Forms: b Zg one
-- statement:
--   The Forms construction uses the b Zg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCo.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCo.lean#L40-L42

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_ec.hex_ab.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Forms.bZg_one (z0 : Fin (D.R.N D.R.m) → D.host.E) : bZg u z0 1 = bZ u z0 := by sorry
