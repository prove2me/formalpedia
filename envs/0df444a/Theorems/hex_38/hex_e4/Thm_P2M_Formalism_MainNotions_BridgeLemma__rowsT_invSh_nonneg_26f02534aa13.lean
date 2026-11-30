-- Prove2me | Theorems.hex_38.hex_e4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_nonneg_26f02534aa13
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_nonneg_26f02534aa13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:25.191157+00:00
-- url     : https://prove2.me/theorems/38e4803a-6b9c-5b25-bd77-3291fa2d2652
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh nonneg 26f02534aa13: P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh nonneg 26f02534aa13
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh nonneg 26f02534aa13 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T inv Sh nonneg 26f02534aa13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L834-L837
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L834-L837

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
open NumberField
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_nonneg_26f02534aa13 (T T' : ℕ) (F : LFlag (hS D) D.R.rS (T : D.host.E)) (F' : LFlag (hS D) D.R.rS (T' : D.host.E))
    (φ : D.host.E →+* ℂ) : 0 ≤ invSh T T' F F' φ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_invSh_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_invSh_nonneg_26f02534aa13
