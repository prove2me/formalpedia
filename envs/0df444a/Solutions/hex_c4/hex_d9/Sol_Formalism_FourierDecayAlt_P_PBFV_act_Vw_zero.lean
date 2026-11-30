-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBFV.act_Vw_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:52:30.553377+00:00
-- url     : https://prove2.me/submissions/0cb0ef54-153d-4337-b2e4-e178279ee638

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_c0.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_78.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVstep
import Theorems.hex_52.hex_d1.Thm_Formalism_FourierDecayAlt_P5_act_io
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_b6.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd11_liftMatrix_one
import Theorems.hex_93.hex_87.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_one
import Theorems.hex_94.hex_05.Thm_Formalism_FourierDecayAlt_P_Wd8_liftMatrix_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBFV
theorem _root_.solution (w : List (Letter ℂ S)) (x : Ix S → RadSp k r z z' π π') :
    act (Vw (mkP (1 : Module.End ℂ (RadSp k r z z' π π')) 1) 0 w) x = x := by
  have hU : ∀ w : List (Letter ℂ S), (UUiw (0 : ℂ) w : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) = 1 := by
    intro w
    induction w with
    | nil => rfl
    | cons l w ih =>
      rw [UUiw, ih, mul_one]
      have h0 : (Uinv (A := Pr (RadSp k r z z' π π')) (if l.plus then (0 : ℂ) else star 0)) = 1 := by
        rw [star_zero, ite_self]
        unfold Uinv
        rw [map_zero]
        exact Matrix.one_fin_two.symm
      rw [h0, Formalism.FourierDecayAlt.P.Wd11.liftMatrix_one, Formalism.FourierDecayAlt.P.Wd1.ins_one]
  have h1 : (mkP (1 : Module.End ℂ (RadSp k r z z' π π')) 1) = 1 := rfl
  funext a
  rw [Vw, hU, mul_one, h1, act_io]
  rfl
end Formalism.FourierDecayAlt.P.PBFV
