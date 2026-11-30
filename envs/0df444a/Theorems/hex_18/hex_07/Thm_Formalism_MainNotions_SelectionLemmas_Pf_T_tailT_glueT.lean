-- Prove2me | Theorems.hex_18.hex_07.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_tailT_glueT
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.tailT_glueT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:42:28.420144+00:00
-- url     : https://prove2.me/theorems/1807b9fb-7c29-5593-ba61-cc06e46e45b5
-- title:
--   T: tail T glue T
-- statement:
--   The T construction uses the tail T glue T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TailTGlueT.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TailTGlueT.lean#L17-L22

import Definitions.hex_ab.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DplusLeBeA
import Definitions.hex_3f.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TailTGlueT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.tailT_glueT (t : ℕ) (ht : t ≤ r) (be : ℤ) (τ : Fin (K + t) → ℤ) : tailT (r := r) t (glueT t be τ) = τ := by sorry
