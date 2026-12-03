-- Prove2me | Theorems.hex_42.hex_e8.Thm_Formalism_L2_Herm_JoinTied_piT_lev
-- name    : Formalism.L2.Herm.JoinTied.piT_lev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:43.137206+00:00
-- url     : https://prove2.me/theorems/42e8ebb0-fd7c-5133-82d3-dde118442b52
-- title:
--   Join Tied: pi T lev
-- statement:
--   The Join Tied construction uses the pi T lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/StarConj.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/StarConj.lean#L87-L92

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Herm.JoinTied.piT_lev {D : D7} {X : FullTied D} {lev : LevelData D} {eX : ErrX D} {Gt : GatTies D}
    (J : JoinTied X lev eX Gt) : PiTLevel D lev eX := by sorry
