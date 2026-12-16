-- Prove2me | solution 1 for GlobalTheory.FrameB.thU_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:23:24.340861+00:00
-- url     : https://prove2.me/submissions/e8199b4c-03be-4e66-a2c1-50c0024d74bd

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_1e.hex_f5.Thm_GlobalTheory_FrameB_thU_cD
import Theorems.hex_50.hex_4d.Thm_GlobalTheory_FrameB_thU_dMat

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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}
namespace GlobalTheory.FrameB
theorem _root_.solution (U' : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
    (hUU : ∀ v s, U' v s * U v s = 1) (P : DA X Kc j) : thU X Kc j U' (thU X Kc j U P) = P := by
  have hc : (thU X Kc j U').comp (thU X Kc j U) = AlgHom.id _ _ := by
    refine MvPolynomial.algHom_ext fun z => ?_
    obtain ⟨v, s, a, b⟩ := z
    have h1 : ((dMat X Kc j v s).map (thU X Kc j U)).map (thU X Kc j U') = dMat X Kc j v s := by
      rw [thU_dMat, Matrix.map_mul, thU_dMat]
      have h2 : ((U v s).map (cD X Kc j)).map (thU X Kc j U') = (U v s).map (cD X Kc j) :=
        Matrix.ext fun a b => by rw [Matrix.map_apply, Matrix.map_apply, thU_cD]
      rw [h2, Matrix.mul_assoc, ← Matrix.map_mul, hUU, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact congrFun (congrFun h1 a) b
  exact congrArg (fun φ => φ P) hc
end GlobalTheory.FrameB
