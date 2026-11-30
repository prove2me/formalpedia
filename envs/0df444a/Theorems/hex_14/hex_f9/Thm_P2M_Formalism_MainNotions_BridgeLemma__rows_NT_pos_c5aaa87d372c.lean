-- Prove2me | Theorems.hex_14.hex_f9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_NT_pos_c5aaa87d372c
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_NT_pos_c5aaa87d372c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:48:30.704949+00:00
-- url     : https://prove2.me/theorems/14f9c86d-0470-5dce-8744-15b3542afde3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows NT pos c5aaa87d372c: P2 M Formalism Main Notions Bridge Lemma  rows NT pos c5aaa87d372c
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows NT pos c5aaa87d372c construction uses the P2 M Formalism Main Notions Bridge Lemma  rows NT pos c5aaa87d372c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsLab.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsLab.lean#L30-L31

import Definitions.hex_71.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsFibres
import Definitions.hex_c2.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsCnt
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_70.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsSiz
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_NT_pos_c5aaa87d372c (D : D7) (w : D.what₂.Word) : 0 < NT D w := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_NT_pos» := P2M_Formalism_MainNotions_BridgeLemma__rows_NT_pos_c5aaa87d372c
