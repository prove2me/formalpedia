-- Prove2me | Theorems.hex_43.hex_c9.Thm_Formalism_MainNotions_J_size_bounds_of_kernels_and_norms
-- name    : Formalism.MainNotions.J.size_bounds_of_kernels_and_norms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:00:48.122136+00:00
-- url     : https://prove2.me/theorems/43c9da5c-a346-5b41-a19b-975f68eebbe1
-- title:
--   J: size bounds of kernels and norms
-- statement:
--   The J construction uses the size bounds of kernels and norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLk.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLk.lean#L40-L43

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

theorem Formalism.MainNotions.J.size_bounds_of_kernels_and_norms {C : ℝ} (h1 : SZKer D L C) (h3 : APlusShape D L) (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u)
    (hS : PtBSize D L C) : Formalism.MainNotions.LocalQuadraticParts.adm7 D L C := by sorry
