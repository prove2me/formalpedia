-- Prove2me | Theorems.hex_22.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_f12880786a6f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_f12880786a6f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:24.298505+00:00
-- url     : https://prove2.me/theorems/22146be0-a536-59ad-bb4a-dba676adc1ca
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T small f12880786a6f: P2 M Formalism Main Notions Bridge Lemma  rows T small f12880786a6f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T small f12880786a6f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T small f12880786a6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L945-L1037
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L945-L1037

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_f12880786a6f (hS : Cnt.Stand D u u') (hrd : 0 < D.host.rdE) (t t' : D.s.Term u u')
    (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) (hG' : D.s.Gterm t' ≠ 0) (hrel' : D.s.relevant t')
    (hB : ((Tu D u : ℝ) * (Tu D u' : ℝ) / (gS D : ℝ) ^ 2) ^ ((D.R.f : ℝ) / 2) ≤
      placeProd (fun τ : D.host.E →+* ℂ =>
        chSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) τ * invSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t') τ +
          invSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) τ * chSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t') τ)) :
    (Dr (X.fl t) (X.fl' t) ≠ 0 ∧ ∏ τ, min (nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ)) (Tr D u') ≤
        (4 * Real.sqrt (Tr D u' / Tr D u) * (gS D : ℝ)) ^ D.R.f) ∨
    (Dr (X.fl t') (X.fl' t') ≠ 0 ∧ ∏ τ, min (nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t' τ)) (Tr D u') ≤
        (4 * Real.sqrt (Tr D u' / Tr D u) * (gS D : ℝ)) ^ D.R.f) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_small» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_f12880786a6f
