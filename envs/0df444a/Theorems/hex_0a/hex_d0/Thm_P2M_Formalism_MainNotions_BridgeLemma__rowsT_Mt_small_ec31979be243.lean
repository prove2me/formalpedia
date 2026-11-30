-- Prove2me | Theorems.hex_0a.hex_d0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Mt_small_ec31979be243
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rowsT_Mt_small_ec31979be243
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:30.338714+00:00
-- url     : https://prove2.me/theorems/0ad0765d-42a7-50de-982d-ef4d881f2ab6
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows T Mt small ec31979be243: P2 M Formalism Main Notions Bridge Lemma  rows T Mt small ec31979be243
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows T Mt small ec31979be243 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows T Mt small ec31979be243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L1057-L1127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsTrm.lean#L1057-L1127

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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)

theorem P2M_Formalism_MainNotions_BridgeLemma__rowsT_Mt_small_ec31979be243 {C δ C₁ C₂ : ℝ} (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) (hD : Dr (X.fl t) (X.fl' t) ≠ 0) (hC : 1 ≤ C) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hg : 0 < gg D) (hk : 1 ≤ D.R.k)
    (hlow : ∀ τ, (D.R.k : ℝ) ^ (3 * D.R.rS) ≤ gg D ^ (-(D.R.m : ℝ)) * Tcrit D u' τ)
    (hsm : ∏ τ, min (nuV (Tr D u) (Y.W τ).z (Y.W τ).z' (Y.γ t τ)) (Tr D u') ≤ (C₁ * (gS D : ℝ)) ^ D.R.f)
    (hC2 : ∏ τ, tvPr D τ u' ≤ C₂) :
    rows_Mt Y C δ t ≤ C₂ * (C₁ * (gS D : ℝ) * gg D ^ (-(D.R.m : ℝ)) *
      (C / D.R.k) ^ (2 * (D.R.rS : ℝ) * (1 - δ))) ^ D.R.f := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rowsT_Mt_small» := P2M_Formalism_MainNotions_BridgeLemma__rowsT_Mt_small_ec31979be243
