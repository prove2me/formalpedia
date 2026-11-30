-- Prove2me | Theorems.hex_16.hex_85.Thm_P2M_Formalism_MainNotions_BridgeLemma__norm_T_le_pow_ba8b55eadaf2
-- name    : P2M_Formalism_MainNotions_BridgeLemma__norm_T_le_pow_ba8b55eadaf2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:07.729215+00:00
-- url     : https://prove2.me/theorems/168568e0-cd71-5308-b25f-ab667c54ae8b
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  norm T le pow ba8b55eadaf2: P2 M Formalism Main Notions Bridge Lemma  norm T le pow ba8b55eadaf2
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  norm T le pow ba8b55eadaf2 construction uses the P2 M Formalism Main Notions Bridge Lemma  norm T le pow ba8b55eadaf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L78-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L78-L87

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)

theorem P2M_Formalism_MainNotions_BridgeLemma__norm_T_le_pow_ba8b55eadaf2 {C' Cl Cg cb Cu cT CT C0 : ℝ} (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (u : D.what₂.Word) :
    NT D u ≤ large₂.sc.b ^ (CT * (D.R.m : ℝ) * D.R.f) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«norm_T_le_pow» := P2M_Formalism_MainNotions_BridgeLemma__norm_T_le_pow_ba8b55eadaf2
