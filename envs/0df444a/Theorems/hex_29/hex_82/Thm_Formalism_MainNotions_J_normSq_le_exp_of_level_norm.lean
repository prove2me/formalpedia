-- Prove2me | Theorems.hex_29.hex_82.Thm_Formalism_MainNotions_J_normSq_le_exp_of_level_norm
-- name    : Formalism.MainNotions.J.normSq_le_exp_of_level_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:11:18.134394+00:00
-- url     : https://prove2.me/theorems/2982f8dd-a0b6-5a54-a439-e55d977d25f1
-- title:
--   J: norm Sq le exp of level norm
-- statement:
--   The J construction uses the norm Sq le exp of level norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLk.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLk.lean#L27-L30

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.normSq_le_exp_of_level_norm {C : ℝ} (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) (hS : PtBSize D L C) :
    ∀ u (h : (D.fm u).PRat) s, Formalism.MainNotions.LocalQuadraticParts.pSq D u h s ≤ Real.exp (SZbP D L C u) := by sorry
