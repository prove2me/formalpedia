-- Prove2me | Theorems.hex_08.hex_06.Thm_Formalism_L2_G_Cmp_withFirst_vram
-- name    : Formalism.L2.G.Cmp.withFirst_vram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:53.466126+00:00
-- url     : https://prove2.me/theorems/0806fd4d-dc66-5694-b4c9-ff88a8b928ff
-- title:
--   Cmp: with First vram
-- statement:
--   The Cmp construction uses the with First vram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ComparisonZeroEmbedding.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ComparisonZeroEmbedding.lean#L192-L197

import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp

theorem Formalism.L2.G.Cmp.withFirst_vram {D : D7} (c : LatCmp D) (Tw : TwForms D) (Y : LatInst D)
    (M : ∀ u w hg, CmpMaps c Tw u w hg (Y.Lv u w hg)) : c.VramDef (withFirst c Tw Y M) := by sorry
