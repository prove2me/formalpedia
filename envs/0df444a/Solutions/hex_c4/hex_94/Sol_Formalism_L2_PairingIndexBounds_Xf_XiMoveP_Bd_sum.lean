-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:42:47.660999+00:00
-- url     : https://prove2.me/submissions/89471a87-2822-433a-9136-a739e19f0971

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_02.hex_7e.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sum_le__169c8f6735d9
import Theorems.hex_7c.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Bd
theorem _root_.solution {ι : Type*} (s : Finset ι) {a : ι → D.host.K} {e1 e2 : ℤ} (ha : ∀ i ∈ s, Bd D lam (a i) e1 e2) :
    Bd D lam (∑ i ∈ s, a i) e1 e2 :=
  ⟨by rw [map_sum]; exact norm_sum_le' _ _ (pz_pos _).le fun i hi => (ha i hi).1,
   by rw [map_sum]; exact norm_sum_le' _ _ (pz_pos _).le fun i hi => (ha i hi).2⟩
end Bd
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
