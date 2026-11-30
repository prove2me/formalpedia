-- Prove2me | Theorems.hex_3a.hex_be.Thm_P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_height_8e5da8256dea
-- name    : P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_height_8e5da8256dea
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:59:52.247118+00:00
-- url     : https://prove2.me/theorems/3abe5dee-9bff-5952-b22b-ac9f1cb0cab1
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  one le gram height 8e5da8256dea: P2 M Formalism Main Notions Bridge Lemma  one le gram height 8e5da8256dea
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  one le gram height 8e5da8256dea construction uses the P2 M Formalism Main Notions Bridge Lemma  one le gram height 8e5da8256dea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericCountAllConstants.lean#L56-L58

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

theorem P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_height_8e5da8256dea (C : ℝ) (Z : GramM D) : 1 ≤ HHZ D large₂.sc.b C Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«one_le_gram_height» := P2M_Formalism_MainNotions_BridgeLemma__one_le_gram_height_8e5da8256dea
