-- Prove2me | solution 1 for GlobalTheory.FrameB.even_dyMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:03:25.327822+00:00
-- url     : https://prove2.me/submissions/b187f6a4-95d9-4138-b563-9eb2ab9e078f

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_26.hex_d8.Thm_GlobalTheory_FrameB_thU_dyMat
import Theorems.hex_f8.hex_0d.Thm_GlobalTheory_FrameB_mapT_dyMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
namespace GlobalTheory.FrameB
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) (h : U v s = W v s) :
    (dyMat X Kc j v s).map (thU X Kc j U) = (dyMat X Kc j v s).map (mapT X Kc j W) := by
  rw [thU_dyMat, mapT_dyMat, h, Matrix.mul_assoc]
end GlobalTheory.FrameB
