-- Prove2me | Theorems.hex_0b.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_int_of_sg
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.int_of_sg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:47:55.579294+00:00
-- url     : https://prove2.me/theorems/0b4dd507-a9c7-5670-9a40-1e6f24eb9ff0
-- title:
--   Xi Move P: int of sg
-- statement:
--   The Xi Move P construction uses the int of sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1056-L1061
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1056-L1061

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.int_of_sg {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) {t : ℝ} (h : ∃ k : ℤ, (sg : ℝ) * t = k) :
    ∃ k : ℤ, t = k := by sorry
