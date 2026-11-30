-- Prove2me | Theorems.hex_3c.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_deg_term_e40572e85616
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_deg_term_e40572e85616
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:54.779424+00:00
-- url     : https://prove2.me/theorems/3cdf46de-4403-5a4b-8ef0-3dd4083483eb
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows deg term e40572e85616: P2 M Formalism Main Notions Bridge Lemma  rows deg term e40572e85616
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows deg term e40572e85616 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows deg term e40572e85616 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L111-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L111-L130

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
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
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_deg_term_e40572e85616 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (t : D.s.Term u u')
    (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) :
    aT X t / Real.sqrt (dimPi (hc := D.hcW) u) ≤ rows_alD D large₂ u u' c Ca C2 Ch q (termReducedGramMatrix Y h.hH h.hHH t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_deg_term» := P2M_Formalism_MainNotions_BridgeLemma__rows_deg_term_e40572e85616
