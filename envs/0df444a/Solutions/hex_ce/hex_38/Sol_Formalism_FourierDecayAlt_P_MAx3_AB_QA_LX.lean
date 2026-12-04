-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.QA_LX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:36.527153+00:00
-- url     : https://prove2.me/submissions/59b41acb-4792-4536-9f4f-e6a8c0977f8f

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
import Theorems.hex_e8.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_CF_mul
import Theorems.hex_e1.hex_e3.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_D
import Theorems.hex_00.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Dbi
import Theorems.hex_8e.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_zero
import Theorems.hex_fc.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_add
import Theorems.hex_36.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_smul
import Theorems.hex_b5.hex_a2.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_Z_CF_pow__c115bf267f33
import Theorems.hex_a4.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_hatv_past_G
import Theorems.hex_c5.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_minus_sub_hat
import Theorems.hex_07.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Gs
import Theorems.hex_b9.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_QA_term
import Theorems.hex_04.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_left_cond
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {m0 : ℕ} (hD : JDecay P L j m0) (hA : JAdj P L j m0) {N n k m : ℕ} (hm0 : N + (N + 2) ≤ m0)
    (hγ : L.Di ^ k * L.Db ^ n * L.Dbi ^ N ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L) {ψ : ℝ → ℝ} (hψ : admitted ψ) {x : A P (DQ P)}
    (hx : x ∈ NFD L N) {X : A P (DQ P)} (hX : X ∈ minusHats L) {β : A P (DQ P)} (hβ : β ∈ Formalism.FourierDecayAlt.P.MAx3.I4.SB L)
    {H : List (A P (DQ P))} (hH : ∀ h ∈ H, h ∈ plusHats L) (hl : H.length = N + 1) :
    QA L j (Ph P ψ * x) (X * (β * (L.D ^ n * L.Dbi ^ k) * G.Gs P (-1) ^ m) * H.prod) := by
  have hz := hatv_past_G hTTp hL hLaw hX hβ n k m
  have hs : CF (L.D ^ n * L.Dbi ^ k * G.Gs P (-1) ^ m) _ :=
    CF_mul (CF_mul (CF_pow' (cf_D hTTp.le hL) n) (CF_pow' (cf_Dbi hTTp.le hL) k)) (CF_pow' (cf_Gs (-1)) m)
  have hsa := left_cond hTTp hL hLaw (m := m) hγ hψ hx
  suffices key : ∀ z ∈ MSG L n k m, QA L j (Ph P ψ * x) (z * H.prod) from key _ hz
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨β', X', hβ', hX', rfl⟩ := hz
    have e : β' * (L.D ^ n * L.Dbi ^ k) * G.Gs P (-1) ^ m * X' * H.prod =
        β' * (L.D ^ n * L.Dbi ^ k * G.Gs P (-1) ^ m) * (X' :: H).prod := by
      rw [List.prod_cons]; simp only [mul_assoc]
    rw [e]
    refine QA_term hTTp hL hLaw hD hA hβ' hs (fun h hh => ?_) (k := N) (by simp [hl]; omega) hsa
    rcases List.mem_cons.1 hh with rfl | hh
    · exact minus_sub_hat hTTp hL hLaw hX'
    · exact Or.inl (Or.inl (hH h hh))
  | zero => rw [zero_mul]; exact QA_zero _
  | add a b _ _ h1 h2 => rw [add_mul]; exact QA_add h1 h2
  | smul c a _ h1 => rw [smul_mul_assoc]; exact QA_smul c h1
end Formalism.FourierDecayAlt.P.MAx3.AB
