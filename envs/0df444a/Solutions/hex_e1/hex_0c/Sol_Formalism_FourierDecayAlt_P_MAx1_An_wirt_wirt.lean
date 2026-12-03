-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.wirt_wirt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:21:55.364493+00:00
-- url     : https://prove2.me/submissions/f4b3cc54-814a-45b1-aed0-102da7e4caa1

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_An_WL_apply
import Theorems.hex_60.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_eq
import Theorems.hex_91.hex_34.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_An_le_sm__f0963c532144
import Theorems.hex_67.hex_c1.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_wirt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (v w : M.Var r) {F : E r → ℂ} {s : Set (E r)} (hs : IsOpen s) (hF : ContDiffOn ℝ sm F s)
    {x : E r} (hx : x ∈ s) : wirt v (wirt w F) x = wirt w (wirt v F) x := by
  have hFx : ContDiffAt ℝ sm F x := hF.contDiffAt (hs.mem_nhds hx)
  have hsym : IsSymmSndFDerivAt ℝ F x := hFx.isSymmSndFDerivAt (by simpa using le_sm' 2)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hFx.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; simpa using le_sm' 2)).differentiableAt one_ne_zero
  have key : ∀ u : M.Var r, fderiv ℝ (wirt u F) x = (WL u).comp (fderiv ℝ (fderiv ℝ F) x) := by
    intro u
    rw [wirt_eq]
    exact ((WL u).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have e1 : wirt v (wirt w F) x = WL v (fderiv ℝ (wirt w F) x) := by rw [wirt_eq v (wirt w F)]
  have e2 : wirt w (wirt v F) x = WL w (fderiv ℝ (wirt v F) x) := by rw [wirt_eq w (wirt v F)]
  rw [e1, e2, key, key]
  simp only [WL_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  rw [hsym (dirE w) (dirE v), hsym (dirE w) (Complex.I • dirE v), hsym (Complex.I • dirE w) (dirE v),
    hsym (Complex.I • dirE w) (Complex.I • dirE v)]
  ring
end Formalism.FourierDecayAlt.P.MAx1.An
