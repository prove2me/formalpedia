-- Prove2me | Theorems.hex_17.hex_d3.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_zcH
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.norm_zcH
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:03.715827+00:00
-- url     : https://prove2.me/theorems/17d31542-e913-5916-ac96-117974757fd8
-- title:
--   Xi Move P: norm zc H
-- statement:
--   The Xi Move P construction uses the norm zc H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L566-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L566-L566

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.norm_zcH (a : ℤ_[p]) : ‖zcH a‖ = ‖a‖ := by sorry
