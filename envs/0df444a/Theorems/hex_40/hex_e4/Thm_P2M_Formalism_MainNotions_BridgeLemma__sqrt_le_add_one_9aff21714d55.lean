-- Prove2me | Theorems.hex_40.hex_e4.Thm_P2M_Formalism_MainNotions_BridgeLemma__sqrt_le_add_one_9aff21714d55
-- name    : P2M_Formalism_MainNotions_BridgeLemma__sqrt_le_add_one_9aff21714d55
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:05.456123+00:00
-- url     : https://prove2.me/theorems/40e441b0-acb9-5a2c-ab26-1604709581e3
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  sqrt le add one 9aff21714d55: P2 M Formalism Main Notions Bridge Lemma  sqrt le add one 9aff21714d55
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  sqrt le add one 9aff21714d55 construction uses the P2 M Formalism Main Notions Bridge Lemma  sqrt le add one 9aff21714d55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L205-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenericAdmissibleAllConstants.lean#L205-L206

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__sqrt_le_add_one_9aff21714d55 (r : ℝ) (hr : 0 ≤ r) : Real.sqrt r ≤ r + 1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«sqrt_le_add_one» := P2M_Formalism_MainNotions_BridgeLemma__sqrt_le_add_one_9aff21714d55
