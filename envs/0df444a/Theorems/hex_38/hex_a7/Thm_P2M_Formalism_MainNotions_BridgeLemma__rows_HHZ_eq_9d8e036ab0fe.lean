-- Prove2me | Theorems.hex_38.hex_a7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_eq_9d8e036ab0fe
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_eq_9d8e036ab0fe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:28.249158+00:00
-- url     : https://prove2.me/theorems/38a77b9b-9950-5776-a0e6-a00cc3230b9f
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows HHZ eq 9d8e036ab0fe: P2 M Formalism Main Notions Bridge Lemma  rows HHZ eq 9d8e036ab0fe
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows HHZ eq 9d8e036ab0fe construction uses the P2 M Formalism Main Notions Bridge Lemma  rows HHZ eq 9d8e036ab0fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L15-L21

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_eq_9d8e036ab0fe (D : D7) (large₂ : SizeData₂ D) (c : ℝ) (Z : GramM D) :
    HHZ D large₂.sc.b c Z = large₂.sc.b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) * sizeZ D large₂.sc.b c Z ^ 4 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_HHZ_eq» := P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_eq_9d8e036ab0fe
