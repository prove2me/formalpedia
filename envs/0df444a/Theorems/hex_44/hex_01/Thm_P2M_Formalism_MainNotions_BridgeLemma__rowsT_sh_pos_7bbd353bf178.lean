-- Prove2me | Theorems.hex_44.hex_01.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:31:43.581211+00:00
-- url     : https://prove2.me/theorems/44012016-b3f1-5a14-b59d-04af258f355e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T sh pos 7bbd353bf178: P2 M Formalism Main Notions Bridge Lemma  rows T sh pos 7bbd353bf178
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T sh pos 7bbd353bf178 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T sh pos 7bbd353bf178 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L899-L905
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L899-L905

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
variable {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178 (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (hD : Dr (X.fl t) (X.fl' t) ≠ 0) (τ : D.what₂.Tau) :
    0 < Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_sh_pos» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
