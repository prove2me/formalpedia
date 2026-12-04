-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:35:39.441588+00:00
-- url     : https://prove2.me/submissions/bae35bd9-afda-4513-a725-3ad80b175a1f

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {p : ℕ} {S : AddSubgroup V} {v : V} (hv : v ∈ S) (k : ℕ) : ((p : ℂ) ^ k) • v ∈ S := by
  have : ((p : ℂ) ^ k) • v = (p ^ k : ℕ) • v := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rfl
  rw [this]; exact nsmul_mem hv _
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
