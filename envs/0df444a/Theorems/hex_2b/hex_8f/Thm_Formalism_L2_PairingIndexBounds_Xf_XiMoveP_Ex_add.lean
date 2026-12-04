-- Prove2me | Theorems.hex_2b.hex_8f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ex_add
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ex_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:52.539467+00:00
-- url     : https://prove2.me/theorems/2b8f4c8f-f36c-5d5d-bfd9-53b510c59f30
-- title:
--   Xi Move P: Ex add
-- statement:
--   The Xi Move P construction uses the Ex add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1043-L1044
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1043-L1044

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ex_add (s t : ℝ) : Ex (s + t) = Ex s * Ex t := by sorry
