-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.Z2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:35:18.106335+00:00
-- url     : https://prove2.me/submissions/280fd344-53a1-4ae5-83ed-a7a9fc3bf13f

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_bd.hex_f6.Thm_Formalism_FourierDecayAlt_P_Qx5_duality
import Theorems.hex_d6.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx5_VecRel_cov
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {E : Fin n → Fin n → A} {y : Fin n → A} {ξ : Fin n → ℂ} {ζb : A}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (hE : GlRel E) (h : VecRel E y ξ ζb) (t : ℕ) (a b : Fin (t + 1) → Fin n) (w : ℂ) :
    qminor E a b w * ζb = ζb * qminor E a b w - ∑ p : Fin (t + 1), ∑ q : Fin (t + 1),
      ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * ξ (a p)) •
        (y (b q) * qminor E (a ∘ p.succAbove) (b ∘ q.succAbove) w) := by
  have d0 := duality hE a b w
  have z := Z1 h.cov t b a (((t + 1 : ℕ) : ℂ) - 1 - w)
  have hs : (-1 : ℂ) ^ t * (-1) ^ t = 1 := by rw [← mul_pow]; simp
  have d1 : ∀ p q : Fin (t + 1), qminor (Eop E) (b ∘ p.succAbove) (a ∘ q.succAbove) (((t + 1 : ℕ) : ℂ) - 1 - w - 1) =
      ((-1 : ℂ) ^ t) • qminor E (a ∘ q.succAbove) (b ∘ p.succAbove) w := by
    intro p q
    rw [duality hE (a ∘ q.succAbove) (b ∘ p.succAbove) w, smul_smul, hs, one_smul]
    congr 1
    push_cast
    ring
  have key : ((-1 : ℂ) ^ (t + 1)) • ∑ p : Fin (t + 1), ∑ q : Fin (t + 1), ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * ξ (a q)) •
        (y (b p) * qminor (Eop E) (b ∘ p.succAbove) (a ∘ q.succAbove) (((t + 1 : ℕ) : ℂ) - 1 - w - 1)) =
      -∑ p : Fin (t + 1), ∑ q : Fin (t + 1), ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * ξ (a p)) •
        (y (b q) * qminor E (a ∘ p.succAbove) (b ∘ q.succAbove) w) := by
    rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [d1, mul_smul_comm, smul_smul, smul_smul, ← neg_smul]
    congr 1
    linear_combination (-((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * ξ (a p))) * hs
  rw [d0, smul_mul_assoc, z, mul_smul_comm, smul_add, key, ← sub_eq_add_neg]
end Formalism.FourierDecayAlt.P.Qx5
