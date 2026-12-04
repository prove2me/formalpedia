-- Prove2me | Theorems.hex_02.hex_7e.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sum_le__169c8f6735d9
-- name    : P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sum_le__169c8f6735d9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:47:44.010234+00:00
-- url     : https://prove2.me/theorems/027ee14e-2832-585e-b460-9f6b046f0c97
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sum le  169c8f6735d9: P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sum le  169c8f6735d9
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sum le  169c8f6735d9 construction uses the P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sum le  169c8f6735d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L50-L52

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
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sum_le__169c8f6735d9 {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Xf».«XiMoveP».«norm_sum_le'» := P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sum_le__169c8f6735d9
