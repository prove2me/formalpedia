-- Prove2me | Theorems.hex_16.hex_5b.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_dim_pos_ebf7229493d0
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_dim_pos_ebf7229493d0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:19.897588+00:00
-- url     : https://prove2.me/theorems/165b3083-b826-5cc5-84f7-360c53ac08ce
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows dim pos ebf7229493d0: P2 M Formalism Main Notions Bridge Lemma  rows dim pos ebf7229493d0
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows dim pos ebf7229493d0 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows dim pos ebf7229493d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L117-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDF.lean#L117-L133

import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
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
include Y

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_dim_pos_ebf7229493d0 {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (hF : UnitaryVolumeMass.FormAt D u) :
    0 < dimPi (hc := D.hcW) u := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_dim_pos» := P2M_Formalism_MainNotions_BridgeLemma__rows_dim_pos_ebf7229493d0
