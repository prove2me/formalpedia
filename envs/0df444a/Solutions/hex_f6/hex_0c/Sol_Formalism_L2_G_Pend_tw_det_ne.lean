-- Prove2me | solution 1 for Formalism.L2.G.Pend.tw_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:28.830286+00:00
-- url     : https://prove2.me/submissions/a63672df-faf5-4041-8eb6-a46b58492e94

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_27.hex_22.Thm_Formalism_L2_G_Pend_det_mAt
import Theorems.hex_10.hex_34.Thm_Formalism_L2_G_Pend_hM_mul_gM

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
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    tw X Kc v s (B v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det (hM_mul_gM X Kc j B v s)
  rw [Matrix.det_mul, Matrix.det_one, det_mAt X Kc j v s (B v), h, mul_zero] at h1
  exact zero_ne_one h1
end Formalism.L2.G.Pend
