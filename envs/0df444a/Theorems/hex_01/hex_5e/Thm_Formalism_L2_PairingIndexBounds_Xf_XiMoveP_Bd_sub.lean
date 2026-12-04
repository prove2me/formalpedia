-- Prove2me | Theorems.hex_01.hex_5e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sub
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:51:39.876935+00:00
-- url     : https://prove2.me/theorems/015eac88-3963-5e23-ae6d-a7418f45a14d
-- title:
--   Bd: sub
-- statement:
--   The Bd construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L302-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L302-L304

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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D lam}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.sub {a b : D.host.K} {e1 e2 : ℤ} (ha : Bd D lam a e1 e2) (hb : Bd D lam b e1 e2) :
    Bd D lam (a - b) e1 e2 := by sorry
