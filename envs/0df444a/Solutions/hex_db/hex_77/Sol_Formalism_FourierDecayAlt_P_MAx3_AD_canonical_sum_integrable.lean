-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.canonical_sum_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:03:18.756047+00:00
-- url     : https://prove2.me/submissions/451d9606-0934-4780-9f77-fb4baa7ca7fb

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
import Theorems.hex_fd.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_sc
import Theorems.hex_d7.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_smul_mat
import Theorems.hex_29.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_actA_zero
import Theorems.hex_f8.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_star_word_mem
import Theorems.hex_33.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_add_left
import Theorems.hex_06.hex_83.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_smul_left
import Theorems.hex_9d.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_zero_left
import Theorems.hex_b8.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_int_Z
import Theorems.hex_02.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_adjPure
import Theorems.hex_78.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sc_comm_EC
import Theorems.hex_34.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_closure
import Theorems.hex_53.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_b_mul_Z
import Theorems.hex_af.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_closure_EC_fnP
import Theorems.hex_91.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_star_closure
import Theorems.hex_d0.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_multAdj
import Theorems.hex_a5.hex_7f.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_add_right
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_smul_right
import Theorems.hex_2c.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_zero_right
import Theorems.hex_c2.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_add_right
import Theorems.hex_1c.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_smul_right
import Theorems.hex_7a.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ipA_zero_right
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_9a.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_star_sc
import Theorems.hex_fc.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_one
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_cb.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_star_sc
import Theorems.hex_45.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx1_star_sc
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {m : ℕ} (hD : JDecay P L j m) (hA : JAdj P L j m) (a : A P (DQ P)) :
    ∀ ts : List (ℂ × A P (DQ P) × A P (DQ P) × List (A P (DQ P))), (∀ t ∈ ts, CanonTerm L m a t) →
      (∀ π, Integrable (fun q => evQ P (actA P a j π) q * conj (evQ P (actA P (canonSum ts) j π) q)) (mu0 P.r P.TT)) ∧
      (∀ π, Integrable (fun q => evQ P (actA P (star (canonSum ts) * a) j π) q * conj (evQ P (j π) q)) (mu0 P.r P.TT)) ∧
      ipA P (actA P a j) (actA P (canonSum ts) j) = ipA P (actA P (star (canonSum ts) * a) j) j
  | [], _ => by
    simp only [canonSum, List.map_nil, List.sum_nil, star_zero, zero_mul, F.actA_zero]
    refine ⟨fun π => ?_, fun π => ?_, by rw [ipA_zero_right, ipA_zero_left]⟩ <;>
    · exact (integrable_zero _ _ _).congr (Filter.Eventually.of_forall fun q => by
        show (0 : ℂ) = _; simp [evQ])
  | t :: ts, h => by
    obtain ⟨c, β, s, W⟩ := t
    obtain ⟨hβ, ⟨g, hs⟩, hW, k, hkm, hsa⟩ := h (c, β, s, W) (by simp)
    obtain ⟨i1, i2, ih3⟩ := solution hD hA a ts fun t ht => h t (by simp [ht])
    obtain ⟨C, hC⟩ := SAB_closure hTTp hL hLaw hβ
    obtain ⟨m1, m2, m3⟩ := multAdj hTTp hL hLaw hD hC hs hW (by omega) (by omega) hsa

    have hz : star (β * s) * a ∈ Z P L k := by
      obtain ⟨F, Fb, rfl, -, -⟩ := hs
      have hsb := star_closure hL hLaw hβ
      have hc : star (sc P (DQ P) ((DQ P).fnP F Fb)) * star β = star β * star (sc P (DQ P) ((DQ P).fnP F Fb)) := by
        rw [MAx2.R2.star_sc]
        exact sc_comm_EC (closure_EC_fnP hL hLaw Fb F hsb)
      rw [star_mul, hc, mul_assoc]
      exact b_mul_Z hL hLaw hsb hsa
    have hzW : star W.prod * (star (β * s) * a) ∈ Z P L (k + W.length) := star_word_mem hTTp.le hL hLaw W hW hz
    have pure := adjPure hTTp hL hLaw hD hA W hW k hkm _ hz
    have eT : star (c • (β * s * W.prod)) * a = conj c • (star W.prod * (star (β * s) * a)) := by
      rw [star_smul, smul_mul_assoc, star_mul, mul_assoc]; rfl
    have hj : actA P ([] : List (A P (DQ P))).prod j = j := by rw [List.prod_nil, MAx2.R2.act_one]
    have iT : ∀ π, Integrable (fun q => evQ P (actA P (star (c • (β * s * W.prod)) * a) j π) q *
        conj (evQ P (j π) q)) (mu0 P.r P.TT) := fun π => by
      have := int_Z hTTp hL hLaw hD (by omega) hzW (W := []) (by simp) (by simp) π
      rw [hj] at this
      have e : (fun q => evQ P (actA P (star (c • (β * s * W.prod)) * a) j π) q * conj (evQ P (j π) q)) =
          fun q => conj c * (evQ P (actA P (star W.prod * (star (β * s) * a)) j π) q * conj (evQ P (j π) q)) := by
        funext q; rw [eT, F.actA_smul_mat]
        show (conj c * evQ P (actA P (star W.prod * (star (β * s) * a)) j π) q) * conj (evQ P (j π) q) = _
        ring
      rw [e]; exact this.const_mul _
    have iA : ∀ π, Integrable (fun q => evQ P (actA P a j π) q * conj (evQ P (actA P (c • (β * s * W.prod)) j π) q))
        (mu0 P.r P.TT) := fun π => by
      have e : (fun q => evQ P (actA P a j π) q * conj (evQ P (actA P (c • (β * s * W.prod)) j π) q)) =
          fun q => conj c * (evQ P (actA P a j π) q * conj (evQ P (actA P (β * s * W.prod) j π) q)) := by
        funext q; rw [F.actA_smul_mat]
        show evQ P (actA P a j π) q * conj (c * evQ P (actA P (β * s * W.prod) j π) q) = _
        rw [map_mul]; ring
      rw [e]; exact (m1 π).const_mul _
    have hsum : canonSum ((c, β, s, W) :: ts) = c • (β * s * W.prod) + canonSum ts := by
      simp [canonSum]
    rw [hsum]
    refine ⟨fun π => ?_, fun π => ?_, ?_⟩
    · have e : (fun q => evQ P (actA P a j π) q *
            conj (evQ P (actA P (c • (β * s * W.prod) + canonSum ts) j π) q)) =
          fun q => evQ P (actA P a j π) q * conj (evQ P (actA P (c • (β * s * W.prod)) j π) q) +
            evQ P (actA P a j π) q * conj (evQ P (actA P (canonSum ts) j π) q) := by
        funext q; rw [F.actA_add]
        show evQ P (actA P a j π) q * conj (evQ P (actA P (c • (β * s * W.prod)) j π) q +
          evQ P (actA P (canonSum ts) j π) q) = _
        rw [map_add]; ring
      rw [e]; exact (iA π).add (i1 π)
    · have e : (fun q => evQ P (actA P (star (c • (β * s * W.prod) + canonSum ts) * a) j π) q * conj (evQ P (j π) q)) =
          fun q => evQ P (actA P (star (c • (β * s * W.prod)) * a) j π) q * conj (evQ P (j π) q) +
            evQ P (actA P (star (canonSum ts) * a) j π) q * conj (evQ P (j π) q) := by
        funext q; rw [star_add, add_mul, F.actA_add]
        show (evQ P (actA P (star (c • (β * s * W.prod)) * a) j π) q +
          evQ P (actA P (star (canonSum ts) * a) j π) q) * conj (evQ P (j π) q) = _
        ring
      rw [e]; exact (iT π).add (i2 π)
    · rw [F.actA_add, ipA_add_right iA i1, star_add, add_mul, F.actA_add, ipA_add_left iT i2, ih3]
      congr 1
      rw [F.actA_smul_mat, ipA_smul_right, m3, pure, eT, F.actA_smul_mat, ipA_smul_left]
end Formalism.FourierDecayAlt.P.MAx3.AD
