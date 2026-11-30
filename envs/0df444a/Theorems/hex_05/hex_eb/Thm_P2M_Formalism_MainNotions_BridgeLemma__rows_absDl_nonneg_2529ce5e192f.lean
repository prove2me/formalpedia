-- Prove2me | Theorems.hex_05.hex_eb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_absDl_nonneg_2529ce5e192f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_absDl_nonneg_2529ce5e192f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:00:10.498783+00:00
-- url     : https://prove2.me/theorems/05eb6652-ac88-5cf4-9a5f-c744c283d478
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows abs Dl nonneg 2529ce5e192f: P2 M Formalism Main Notions Bridge Lemma  rows abs Dl nonneg 2529ce5e192f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows abs Dl nonneg 2529ce5e192f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows abs Dl nonneg 2529ce5e192f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L223-L227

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
variable {D : D7}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_absDl_nonneg_2529ce5e192f (hrd : 0 < D.host.rdE) (Z : GramM D) (l : ℕ) (τ : D.what₂.Tau) : 0 ≤ absDl D Z l τ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_absDl_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_absDl_nonneg_2529ce5e192f
