-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.multAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:08.444549+00:00
-- url     : https://prove2.me/submissions/9f1d4271-e50b-4e56-9098-82f49d73e0ef

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_b5.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_evQ_cont
import Theorems.hex_8b.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_mul
import Theorems.hex_0d.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_smul
import Theorems.hex_b7.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_sum
import Theorems.hex_48.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_int_of_sqB
import Theorems.hex_45.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_word
import Theorems.hex_cf.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_zbound
import Theorems.hex_06.hex_2b.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_CF_act
import Theorems.hex_f6.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_eq
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) {a β s : A P (DQ P)} {C : ℝ} (hβ : SAB β C) {g : Qp P.r P.TT → ℂ}
    (hs : CF s g) {W : List (A P (DQ P))} (hW : ∀ x ∈ W, x ∈ hatSet P L) (hWl : W.length ≤ m) {k : ℕ} (hk : k ≤ m)
    (hsa : star s * a ∈ Z P L k) :
    (∀ π, Integrable (fun q => evQ P (actA P a j π) q * conj (evQ P (actA P (β * s * W.prod) j π) q)) (mu0 P.r P.TT)) ∧
    (∀ π, Integrable (fun q => evQ P (actA P (star (β * s) * a) j π) q * conj (evQ P (actA P W.prod j π) q))
      (mu0 P.r P.TT)) ∧
    ipA P (actA P a j) (actA P (β * s * W.prod) j) = ipA P (actA P (star (β * s) * a) j) (actA P W.prod j) := by
  obtain ⟨Mβ, hSA, hC0, hMb⟩ := hβ
  obtain ⟨B, hB, hBb⟩ := zbound hTTp hL hLaw hD hk hsa
  have hS : ∀ q π, evQ P (actA P (star s * a) j π) q = conj (g q) * evQ P (actA P a j π) q := fun q π => by
    rw [F.actA_mul, (CF_act hs _ q π).2]
  have e1 : ∀ q π, evQ P (actA P (β * s * W.prod) j π) q =
      ∑ π', Mβ q π π' * (g q * evQ P (actA P W.prod j π') q) := fun q π => by
    rw [F.actA_mul, F.actA_mul, hSA.1]
    exact Finset.sum_congr rfl fun π' _ => by rw [(CF_act hs _ q π').1]
  have e2 : ∀ q π', evQ P (actA P (star (β * s) * a) j π') q =
      ∑ π, conj (Mβ q π π') * (conj (g q) * evQ P (actA P a j π) q) := fun q π' => by
    rw [star_mul, F.actA_mul, F.actA_mul, (CF_act hs _ q π').2, hSA.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hV : SqB (fun q => ∑ π', ‖evQ P (actA P W.prod j π') q‖) := sqB_sum _ _ fun π' _ => sqB_word hD hW hWl π'
  have hCB : SqB (fun q => C * B q) := sqB_smul hB hC0
  have hcard : SqB (fun q => (Fintype.card (M.Ty P) : ℝ) * (C * B q)) := sqB_smul hCB (Nat.cast_nonneg _)
  have cont : ∀ (x : A P (DQ P)) (y : A P (DQ P)) (π π' : M.Ty P),
      Continuous fun q => evQ P (actA P x j π) q * conj (evQ P (actA P y j π') q) := fun x y π π' =>
    (MAx3.evQ_cont P _).mul (Complex.continuous_conj.comp (MAx3.evQ_cont P _))
  have int1 : ∀ π, Integrable (fun q => evQ P (actA P a j π) q * conj (evQ P (actA P (β * s * W.prod) j π) q))
      (mu0 P.r P.TT) := fun π => by
    refine int_of_sqB (cont _ _ π π) hCB hV fun q => ?_
    rw [e1, norm_mul, Complex.norm_conj]
    calc ‖evQ P (actA P a j π) q‖ * ‖∑ π', Mβ q π π' * (g q * evQ P (actA P W.prod j π') q)‖
        ≤ ‖evQ P (actA P a j π) q‖ * ∑ π', C * (‖g q‖ * ‖evQ P (actA P W.prod j π') q‖) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun π' _ => by
            rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right (hMb q π π') (by positivity))) (norm_nonneg _)
      _ = C * (‖g q‖ * ‖evQ P (actA P a j π) q‖) * ∑ π', ‖evQ P (actA P W.prod j π') q‖ := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C * B q * ∑ π', ‖evQ P (actA P W.prod j π') q‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC0) (hV.2.1 q)
          have := hBb q π; rw [hS, norm_mul, Complex.norm_conj] at this; exact this
  have int2 : ∀ π', Integrable (fun q => evQ P (actA P (star (β * s) * a) j π') q *
      conj (evQ P (actA P W.prod j π') q)) (mu0 P.r P.TT) := fun π' => by
    refine int_of_sqB (cont _ _ π' π') hcard (sqB_word hD hW hWl π') fun q => ?_
    rw [e2, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    calc ∑ π, ‖conj (Mβ q π π') * (conj (g q) * evQ P (actA P a j π) q)‖ ≤ ∑ _π : M.Ty P, C * B q :=
          Finset.sum_le_sum fun π _ => by
            rw [norm_mul, Complex.norm_conj, ← hS]
            exact mul_le_mul (hMb q π π') (hBb q π) (norm_nonneg _) hC0
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨int1, int2, ?_⟩
  rw [ipA_eq, ipA_eq, ← integral_finset_sum _ fun π _ => int1 π, ← integral_finset_sum _ fun π _ => int2 π]
  congr 1; funext q
  simp only [e1, e2, map_sum, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Formalism.FourierDecayAlt.P.MAx3.AD
