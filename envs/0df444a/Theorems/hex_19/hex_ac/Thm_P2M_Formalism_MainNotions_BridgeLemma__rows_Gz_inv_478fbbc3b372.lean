-- Prove2me | Theorems.hex_19.hex_ac.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Gz_inv_478fbbc3b372
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_Gz_inv_478fbbc3b372
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:00:03.240143+00:00
-- url     : https://prove2.me/theorems/19acbebe-4b12-5c57-9b92-56702186fcc4
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Gz inv 478fbbc3b372: P2 M Formalism Main Notions Bridge Lemma  rows Gz inv 478fbbc3b372
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Gz inv 478fbbc3b372 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Gz inv 478fbbc3b372 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L156-L158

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_Gz_inv_478fbbc3b372 {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (T T' : ℝ) (τ : D.what₂.Tau) :
    Gz D T T' Z₂ τ = Gz D T T' Z τ := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_Gz_inv» := P2M_Formalism_MainNotions_BridgeLemma__rows_Gz_inv_478fbbc3b372
