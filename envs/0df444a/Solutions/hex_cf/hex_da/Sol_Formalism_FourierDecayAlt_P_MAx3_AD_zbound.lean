-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.zbound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:25:28.419213+00:00
-- url     : https://prove2.me/submissions/c94665ec-2881-4b55-a1a6-1acbe32ab0a0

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
import Theorems.hex_ba.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_zero
import Theorems.hex_24.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_add
import Theorems.hex_d7.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_smul_mat
import Theorems.hex_29.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_actA_zero
import Theorems.hex_8f.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_SB
import Theorems.hex_30.hex_b3.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ld_zero
import Theorems.hex_bb.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ev_gen
import Theorems.hex_bb.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_zero
import Theorems.hex_44.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_add
import Theorems.hex_0d.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_smul
import Theorems.hex_b7.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_sum
import Theorems.hex_45.hex_3c.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sqB_word
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) {k : ℕ} (hk : k ≤ m) {z : A P (DQ P)} (hz : z ∈ Z P L k) :
    ∃ B, SqB B ∧ ∀ q π, ‖evQ P (actA P z j π) q‖ ≤ B q := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, b, v, hφ, hb, hv, hlen, rfl⟩ := hx
    obtain ⟨C, hC⟩ := I4.PW_SB hTTp hL hLaw hb
    obtain ⟨Mx, hM, e⟩ := ev_gen (j := j) hφ.1 hC
    obtain ⟨Cφ, hCφ⟩ := hφ.2.2 0
    refine ⟨fun q => |Cφ| * (C * ∑ π', ‖evQ P (actA P v.prod j π') q‖),
      sqB_smul (sqB_smul (sqB_sum _ _ fun π' _ => sqB_word hD hv (hlen.trans hk) π') hC.1) (abs_nonneg _),
      fun q π => ?_⟩
    have h1 : |φ (Gq P q)| ≤ |Cφ| := by
      have := hCφ _ (Gq_pos P q); rw [ld_zero (Gq_pos P q)] at this; exact this.trans (le_abs_self _)
    rw [e v q π, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul h1 ((norm_sum_le _ _).trans ?_) (norm_nonneg _) (abs_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π' _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM q π π') (norm_nonneg _)
  | zero => exact ⟨fun _ => 0, sqB_zero, fun q π => by rw [F.actA_zero]; simp [evQ]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨B1, hB1, e1⟩ := h1
    obtain ⟨B2, hB2, e2⟩ := h2
    refine ⟨fun q => B1 q + B2 q, sqB_add hB1 hB2, fun q π => ?_⟩
    rw [F.actA_add]
    exact (norm_add_le _ _).trans (add_le_add (e1 q π) (e2 q π))
  | smul c x _ h1 =>
    obtain ⟨B, hB, e⟩ := h1
    refine ⟨fun q => ‖c‖ * B q, sqB_smul hB (norm_nonneg _), fun q π => ?_⟩
    rw [F.actA_smul_mat]
    show ‖c * evQ P (actA P x j π) q‖ ≤ _
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (e q π) (norm_nonneg _)
end Formalism.FourierDecayAlt.P.MAx3.AD
