-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx5.Z1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:02:36.992077+00:00
-- url     : https://prove2.me/submissions/fc174862-4636-442c-87c8-65eb90f6e4a2

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Theorems.hex_80.hex_e3.Thm_Formalism_FourierDecayAlt_P_Qx5_qminor_zero
import Theorems.hex_a8.hex_31.Thm_Formalism_FourierDecayAlt_P_Qx5_expFirstCol
import Theorems.hex_f8.hex_01.Thm_P2M_Formalism_FourierDecayAlt_P_Qx5_CovRel_T__b7f2abf56256
import Theorems.hex_be.hex_2a.Thm_Formalism_FourierDecayAlt_P_Qx5_minor_expansion_key_identity
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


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
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} {E : Fin n → Fin n → A} {η : Fin n → A} {x : Fin n → ℂ} {ζ : A}
namespace Formalism.FourierDecayAlt.P.Qx5
theorem _root_.solution (h : CovRel E η x ζ) : ∀ (t : ℕ) (a b : Fin (t + 1) → Fin n) (w : ℂ),
    qminor E a b w * ζ = ζ * qminor E a b w + ∑ p : Fin (t + 1), ∑ q : Fin (t + 1),
      ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * x (b q)) •
        (η (a p) * qminor E (a ∘ p.succAbove) (b ∘ q.succAbove) (w - 1)) := by
  intro t
  induction t with
  | zero =>
    intro a b w
    rw [expFirstCol E a b w]
    simp only [qminor_zero, mul_one, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul,
      one_mul]
    exact h.Tζ w _ _
  | succ t ih =>
    intro a b w
    have step : ∀ l : Fin (t + 2), (Tm E w (a l) (b 0) * qminor E (a ∘ l.succAbove) (b ∘ Fin.succ) (w - 1)) * ζ =
        ζ * (Tm E w (a l) (b 0) * qminor E (a ∘ l.succAbove) (b ∘ Fin.succ) (w - 1)) +
        x (b 0) • (η (a l) * qminor E (a ∘ l.succAbove) (b ∘ Fin.succ) (w - 1)) +
        Tm E w (a l) (b 0) * ∑ q : Fin (t + 1), ∑ p : Fin (t + 1),
          ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * x ((b ∘ Fin.succ) q)) •
            (η ((a ∘ l.succAbove) p) * qminor E ((a ∘ l.succAbove) ∘ p.succAbove) ((b ∘ Fin.succ) ∘ q.succAbove) (w - 1 - 1)) := by
      intro l
      rw [mul_assoc, ih, mul_add, ← mul_assoc, h.Tζ, add_mul, smul_mul_assoc, mul_assoc, Finset.sum_comm]
    have hR : ∑ p : Fin (t + 2), ∑ q : Fin (t + 2), ((-1 : ℂ) ^ ((p : ℕ) + (q : ℕ)) * x (b q)) •
          (η (a p) * qminor E (a ∘ p.succAbove) (b ∘ q.succAbove) (w - 1)) =
        ∑ l : Fin (t + 2), ((-1 : ℂ) ^ (l : ℕ)) • (x (b 0) • (η (a l) * qminor E (a ∘ l.succAbove) (b ∘ Fin.succ) (w - 1))) +
        ∑ q : Fin (t + 1), ∑ p : Fin (t + 2), ((-1 : ℂ) ^ ((p : ℕ) + (q.succ : ℕ)) * x (b q.succ)) •
          (η (a p) * qminor E (a ∘ p.succAbove) (b ∘ q.succ.succAbove) (w - 1)) := by
      simp only [Fin.sum_univ_succ (n := t + 1) (f := fun q : Fin (t + 2) => ((-1 : ℂ) ^ ((_ : ℕ) + (q : ℕ)) * x (b q)) • _)]
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, Fin.succAbove_zero]
      simp
    rw [hR, expFirstCol E a b w, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, step, smul_add, Finset.sum_add_distrib, mul_smul_comm]
    rw [add_assoc]
    congr 2
    rw [← Finset.sum_congr rfl fun q _ => minor_expansion_key_identity h a b w q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
end Formalism.FourierDecayAlt.P.Qx5
