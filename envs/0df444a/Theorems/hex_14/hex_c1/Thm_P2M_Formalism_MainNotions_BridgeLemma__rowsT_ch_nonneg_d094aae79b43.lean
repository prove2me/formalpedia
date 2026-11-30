-- Prove2me | Theorems.hex_14.hex_c1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_nonneg_d094aae79b43
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_nonneg_d094aae79b43
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:00:58.036435+00:00
-- url     : https://prove2.me/theorems/14c1a738-81b8-5a41-9be2-72c32ce51031
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T ch nonneg d094aae79b43: P2 M Formalism Main Notions Bridge Lemma  rows T ch nonneg d094aae79b43
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T ch nonneg d094aae79b43 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T ch nonneg d094aae79b43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L824-L827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L824-L827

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_nonneg_d094aae79b43 (T T' : ℕ) (F : LFlag (hS D) D.R.rS (T : D.host.E)) (F' : LFlag (hS D) D.R.rS (T' : D.host.E))
    (φ : D.host.E →+* ℂ) : 0 ≤ Lat.ch T T' F F' φ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_ch_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_nonneg_d094aae79b43
