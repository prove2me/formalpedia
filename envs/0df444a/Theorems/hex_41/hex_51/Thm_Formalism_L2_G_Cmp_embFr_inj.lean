-- Prove2me | Theorems.hex_41.hex_51.Thm_Formalism_L2_G_Cmp_embFr_inj
-- name    : Formalism.L2.G.Cmp.embFr_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:55.943694+00:00
-- url     : https://prove2.me/theorems/41519e11-c0a0-51c1-8c28-20139b52d70f
-- title:
--   Cmp: emb Fr inj
-- statement:
--   The Cmp construction uses the emb Fr inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RecThm.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/RecThm.lean#L15-L23

import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}

theorem Formalism.L2.G.Cmp.embFr_inj (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) : Function.Injective (embFr T u) := by sorry
