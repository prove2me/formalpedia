-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorCommutation.minorVec_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:41:46.555853+00:00
-- url     : https://prove2.me/submissions/7b5116c2-cae1-47d2-9db3-83cb3f414d0f

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Theorems.hex_65.hex_ce.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_Tm_comm
import Theorems.hex_eb.hex_35.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_commute_qminor
import Theorems.hex_7d.hex_12.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_rowExp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorCommutation
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
namespace Formalism.FourierDecayAlt.P.QuantumMinorCommutation
theorem _root_.solution (hE : GlRel E) (y : Fin n → A) (hy : IsVec E y) {m : ℕ} (a b : Fin (m + 1) → Fin n)
    (l₀ : Fin (m + 1)) (hne : ∀ k, a (l₀.succAbove k) ≠ a l₀) (u : ℂ) :
    qminor E a b u * y (a l₀) = y (a l₀) * qminor E a b u -
      ∑ l : Fin (m + 1), (((-1 : ℤ) ^ ((l₀ : ℕ) + (l : ℕ)) : ℤ) : A) *
        (y (b l) * qminor E (a ∘ l₀.succAbove) (b ∘ l.succAbove) u) := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', rowExp E hE a b l₀ u, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hM : Commute (y (a l₀)) (qminor E (a ∘ l₀.succAbove) (b ∘ l.succAbove) u) := by
    refine commute_qminor E _ _ u _ (fun s s' => ?_)
    have := hy ((a ∘ l₀.succAbove) s) ((b ∘ l.succAbove) s') (a l₀)
    rw [if_neg (show (a ∘ l₀.succAbove) s ≠ a l₀ from hne s), sub_eq_zero] at this
    exact this.symm
  have hT : Tm E (u - (m : ℂ)) (a l₀) (b l) * y (a l₀) - y (a l₀) * Tm E (u - (m : ℂ)) (a l₀) (b l) = -y (b l) := by
    rw [Tm_comm, hy, if_pos rfl]
  have hc : y (a l₀) * (((-1 : ℤ) ^ ((l₀ : ℕ) + (l : ℕ)) : ℤ) : A) =
      (((-1 : ℤ) ^ ((l₀ : ℕ) + (l : ℕ)) : ℤ) : A) * y (a l₀) := (Int.commute_cast _ _).eq
  have hT' : y (b l) = y (a l₀) * Tm E (u - (m : ℂ)) (a l₀) (b l) - Tm E (u - (m : ℂ)) (a l₀) (b l) * y (a l₀) := by
    rw [← neg_sub, hT, neg_neg]
  rw [← mul_assoc (y (a l₀)), hc, mul_assoc _ (y (a l₀)), mul_assoc _ _ (y (a l₀)), mul_assoc _ _ (y (a l₀)),
    ← hM.eq, ← mul_sub]
  congr 1
  rw [hT', sub_mul, mul_assoc, mul_assoc]
end Formalism.FourierDecayAlt.P.QuantumMinorCommutation
