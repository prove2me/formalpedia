-- Prove2me | Theorems.hex_1c.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_gS_pos_f5443c2b5e3e
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_gS_pos_f5443c2b5e3e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:24.281327+00:00
-- url     : https://prove2.me/theorems/1c0e395f-84d3-53a9-abd5-26cd71af208b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T g S pos f5443c2b5e3e: P2 M Formalism Main Notions Bridge Lemma  rows T g S pos f5443c2b5e3e
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T g S pos f5443c2b5e3e construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T g S pos f5443c2b5e3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L726-L730
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L726-L730

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_gS_pos_f5443c2b5e3e {D : D7} {u u' : D.what₂.Word} (h : Cnt.Stand D u u') : (0 : ℝ) < (gS D : ℝ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_gS_pos» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_gS_pos_f5443c2b5e3e
