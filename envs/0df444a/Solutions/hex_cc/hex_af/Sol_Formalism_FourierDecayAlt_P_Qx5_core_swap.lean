-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.core_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:01:13.052184+00:00
-- url     : https://prove2.me/submissions/3ee1589c-069d-4635-b959-d4c6f511b74d

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_84.hex_f3.Thm_Formalism_FourierDecayAlt_P_Qx5_swapSum
import Theorems.hex_7c.hex_d0.Thm_Formalism_FourierDecayAlt_P_Qx5_swap_sign
import Theorems.hex_d5.hex_4e.Thm_P2M_Formalism_FourierDecayAlt_P_Qx5_CovRel_T__b923ad0ccb28
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
variable {E : Fin n → Fin n → A} {η : Fin n → A} {x : Fin n → ℂ} {ζ : A}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (h : CovRel E η x ζ) {t : ℕ} (a : Fin (t + 2) → Fin n) (c : Fin n) (w : ℂ)
    (M : Fin (t + 2) → Fin (t + 1) → A) (hM : ∀ p l, M (p.succAbove l) (l.predAbove p) = M p l) :
    ∑ l : Fin (t + 2), ∑ p : Fin (t + 1),
        ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) • (Tm E w (a l) c * (η (a (l.succAbove p)) * M l p)) =
      -∑ p : Fin (t + 2), ∑ l : Fin (t + 1), ((-1 : ℂ) ^ ((p : ℕ) + (l : ℕ))) • (η (a p) * (Tm E (w - 1) (a (p.succAbove l)) c * M p l)) := by
  have e : ∀ (l : Fin (t + 2)) (p : Fin (t + 1)), ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) • (Tm E w (a l) c * (η (a (l.succAbove p)) * M l p)) =
      ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) • (η (a (l.succAbove p)) * (Tm E (w - 1) (a l) c * M l p)) +
      (((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) • ((if a l = c then η (a (l.succAbove p)) else 0) * M l p) +
       ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) • ((if c = a (l.succAbove p) then η (a l) else 0) * M l p)) := by
    intro l p
    rw [← mul_assoc, h.Tη, add_mul, add_mul, smul_add, smul_add, mul_assoc, add_assoc]
  simp only [e, Finset.sum_add_distrib]
  have s1 := swapSum fun (l : Fin (t + 2)) (p : Fin (t + 1)) => ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) •
    (η (a (l.succAbove p)) * (Tm E (w - 1) (a l) c * M l p))
  have s3 := swapSum fun (l : Fin (t + 2)) (p : Fin (t + 1)) => ((-1 : ℂ) ^ ((l : ℕ) + (p : ℕ))) •
    ((if c = a (l.succAbove p) then η (a l) else 0) * M l p)
  simp only [swap_sign, hM, Fin.succAbove_succAbove_predAbove, neg_smul, Finset.sum_neg_distrib] at s1 s3
  rw [s1, s3]
  simp only [eq_comm (a := c)]
  abel
end Formalism.FourierDecayAlt.P.Qx5
