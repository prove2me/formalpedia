-- Prove2me | solution 1 for Formalism.L2.G.Pend.tau_det_dy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:50:17.221288+00:00
-- url     : https://prove2.me/submissions/5d04126b-d05c-4109-a0e3-98967dd37e28

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_d8.hex_b4.Thm_Formalism_L2_G_Pend_lamB_dyMat
import Theorems.hex_1f.hex_db.Thm_Formalism_L2_G_Pend_det_map_cD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    lamB X Kc j (fun v => (B v)⁻¹) (dyMat X Kc j v s).det = cD X Kc j (ec X Kc j B v s) * (dyMat X Kc j v s).det := by
  rw [AlgHom.map_det]
  show ((dyMat X Kc j v s).map (lamB X Kc j fun v => (B v)⁻¹)).det = _
  rw [lamB_dyMat, Matrix.det_mul, det_map_cD, Matrix.det_transpose]
  rfl
end Formalism.L2.G.Pend
