-- Prove2me | Theorems.hex_41.hex_cf.Thm_Formalism_MainNotions_Inhab_sizeDataLat_of_subsingleton
-- name    : Formalism.MainNotions.Inhab.sizeDataLat_of_subsingleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:04:02.353583+00:00
-- url     : https://prove2.me/theorems/41cfa416-c590-5eaa-80f4-02bb7b121a80
-- title:
--   Inhab: size Data Lat of subsingleton
-- statement:
--   The Inhab construction uses the size Data Lat of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L150-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesLat.lean#L150-L156

import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_d8.hex_96.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.sizeDataLat_of_subsingleton {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (Y : G.LatInst D) (K : G.Consts)
    (hs : ∀ u w hg, Subsingleton (D.gat u w hg).Fn) (hl : ∀ u w, L.lenMN u w = 0) (w : D.what₂.places.Pl) :
    G.LatticeLengthsAtPlace X Y K w := by sorry
