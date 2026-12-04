-- Prove2me | Theorems.hex_0c.hex_93.Thm_Formalism_MainNotions_Gaps_CC_Idx_idxOK_host
-- name    : Formalism.MainNotions.Gaps.CC.Idx.idxOK_host
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:47:02.275605+00:00
-- url     : https://prove2.me/theorems/0c939ccc-c860-597c-b853-c201760e3dcf
-- title:
--   Idx: idx OK host
-- statement:
--   The Idx construction uses the idx OK host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountIdx.lean#L1221-L1223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountIdx.lean#L1221-L1223

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {R : Ranks} (H : Host R)

theorem Formalism.MainNotions.Gaps.CC.Idx.idxOK_host (T : ℕ) (pz : 𝓞 H.E) (piG : Fin 2 → 𝓞 H.E) (h : LevHyp H T pz piG) :
    IdxOK (hostPar H T pz piG) R.f := by sorry
