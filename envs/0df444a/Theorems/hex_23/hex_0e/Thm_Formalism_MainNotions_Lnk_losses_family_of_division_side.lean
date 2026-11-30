-- Prove2me | Theorems.hex_23.hex_0e.Thm_Formalism_MainNotions_Lnk_losses_family_of_division_side
-- name    : Formalism.MainNotions.Lnk.losses_family_of_division_side
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:30.600093+00:00
-- url     : https://prove2.me/theorems/230e2856-bb35-5bfa-800e-905f9b47b30e
-- title:
--   Lnk: losses family of division side
-- statement:
--   The Lnk construction uses the losses family of division side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L16-L40

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ}

theorem Formalism.MainNotions.Lnk.losses_family_of_division_side (Fm : FamP eps) (eL : ℝ) (h5 : LocalQuadraticParts.SlopeLossFamily Fm eL) (hAsk : AskIsF Fm) : LossF Fm eL := by sorry
