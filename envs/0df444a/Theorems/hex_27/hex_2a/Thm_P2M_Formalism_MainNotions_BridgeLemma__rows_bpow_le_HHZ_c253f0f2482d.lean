-- Prove2me | Theorems.hex_27.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_bpow_le_HHZ_c253f0f2482d
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_bpow_le_HHZ_c253f0f2482d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:53.39584+00:00
-- url     : https://prove2.me/theorems/272a1d2b-c263-564a-ae77-5579cdf1244c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows bpow le HHZ c253f0f2482d: P2 M Formalism Main Notions Bridge Lemma  rows bpow le HHZ c253f0f2482d
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows bpow le HHZ c253f0f2482d construction uses the P2 M Formalism Main Notions Bridge Lemma  rows bpow le HHZ c253f0f2482d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L23-L30

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_bpow_le_HHZ_c253f0f2482d (D : D7) (large₂ : SizeData₂ D) {c E : ℝ} (hE : E ≤ c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) (Z : GramM D) :
    large₂.sc.b ^ E ≤ HHZ D large₂.sc.b c Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_bpow_le_HHZ» := P2M_Formalism_MainNotions_BridgeLemma__rows_bpow_le_HHZ_c253f0f2482d
