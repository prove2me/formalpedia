-- Prove2me | Theorems.hex_0f.hex_46.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_inv_e5e6e5290801
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_inv_e5e6e5290801
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:27.576329+00:00
-- url     : https://prove2.me/theorems/0f4624b7-f9a8-59aa-bcf7-172e153d7b7b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows KZ inv e5e6e5290801: P2 M Formalism Main Notions Bridge Lemma  rows KZ inv e5e6e5290801
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows KZ inv e5e6e5290801 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows KZ inv e5e6e5290801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L23-L25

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_inv_e5e6e5290801 {Z Z₂ : GramM D} (h : ZEquiv Z Z₂) (u u' : D.what₂.Word) : rows_KZ D u u' Z₂ = rows_KZ D u u' Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_KZ_inv» := P2M_Formalism_MainNotions_BridgeLemma__rows_KZ_inv_e5e6e5290801
