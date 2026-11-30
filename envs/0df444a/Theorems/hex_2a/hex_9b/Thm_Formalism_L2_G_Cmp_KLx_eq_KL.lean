-- Prove2me | Theorems.hex_2a.hex_9b.Thm_Formalism_L2_G_Cmp_KLx_eq_KL
-- name    : Formalism.L2.G.Cmp.KLx_eq_KL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:47.770155+00:00
-- url     : https://prove2.me/theorems/2a9b1bef-4cef-5f07-9fba-1bbdaad46fc9
-- title:
--   Cmp: KLx eq KL
-- statement:
--   The Cmp construction uses the KLx eq KL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L36-L38

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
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
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u w h Lv}

theorem Formalism.L2.G.Cmp.KLx_eq_KL (j : ℕ) (hK : (Tw.fm u (D.what₂.muAt w)).KRat j) :
    KLx Tw u w j = (Tw.fm u (D.what₂.muAt w)).KL j hK := by sorry
