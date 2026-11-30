-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.comRule_zeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:26.751988+00:00
-- url     : https://prove2.me/submissions/1060a11a-70d3-4301-9722-7e84e890874b

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_dc.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx5_finiteCocycles
import Theorems.hex_1f.hex_91.Thm_Formalism_FourierDecayAlt_P_Qx5_Mop_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_6e.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx6_skip_one_eq_succAbove


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hD : IsOpen D) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) :
    ComRule k r i D E (zetaL k r z z' i) g (fun a => ybv k r z i g a) (xv k r z' i) 1 1 := by
  intro t a b w f hf
  cases t with
  | zero => simp [Mop_zero]
  | succ t =>
    rw [finiteCocycles z z' hD a b w hf hg, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have e1 : (skip1 p : Fin t → Fin (t + 1)) = p.succAbove := Qx6.skip_one_eq_succAbove p
    have e2 : (skip1 q : Fin t → Fin (t + 1)) = q.succAbove := Qx6.skip_one_eq_succAbove q
    show _ = _ • Mop k r i (a ∘ (skip1 p : Fin t → Fin (t + 1))) (b ∘ (skip1 q : Fin t → Fin (t + 1))) (w - 1) f g
    rw [e1, e2]
    congr 1
    ring
end Formalism.FourierDecayAlt.P.Qx5
