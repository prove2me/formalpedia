-- Prove2me | Theorems.hex_0b.hex_56.Thm_Formalism_MainNotions_FamP_parT_Cp__0b567d
-- name    : Formalism.MainNotions.FamP.parT_Cp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:54:37.785777+00:00
-- url     : https://prove2.me/theorems/0b567d2c-1bee-512f-98d9-8ce6e3dec2ea
-- title:
--   Fam P: par T Cp
-- statement:
--   The Fam P construction uses the par T Cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L91-L92

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
open Formalism.MainNotions.FamP
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.FamP.parT_Cp (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : (Fm.parT x hx i).Cp = Fm.Cp := by sorry
