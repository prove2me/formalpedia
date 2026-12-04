-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.theorem_P_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:23:17.494496+00:00
-- url     : https://prove2.me/submissions/362cb2b5-d834-406d-b817-5215619f989c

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
import Theorems.hex_11.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_F_level_unique
import Theorems.hex_8f.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cutWord_of
import Theorems.hex_8b.hex_42.Thm_Formalism_FourierDecayAlt_P_MAx3_F_actA_mul
import Theorems.hex_48.hex_44.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_d_g_sum
import Theorems.hex_83.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_gRw_NF
import Theorems.hex_f0.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_normal_form_two_le_degree
import Theorems.hex_e1.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_admissible_cutoff
import Theorems.hex_33.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_T_memZ
import Theorems.hex_fb.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_chiJ_Ph
import Theorems.hex_7d.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_one
import Theorems.hex_d0.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_multAdj
import Theorems.hex_ad.hex_0c.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_cf_Ph
import Theorems.hex_28.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_star_Ph
import Theorems.hex_23.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_NF
import Theorems.hex_55.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_hsa_U
import Theorems.hex_2e.hex_85.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_actA_finsum
import Theorems.hex_00.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_ipA_sum_left
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_fc.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_one
import Theorems.hex_98.hex_ef.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_one
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_33.hex_da.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic
import Theorems.hex_09.hex_43.Thm_Formalism_FourierDecayAlt_P_sites_admissible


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt.P.MAx3.Z
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ThmPAdj := by
  intro P l L j lam α β Lb c Ntot hH N Y hN hB ε hε
  have hz := T_memZ hH Y hN hB hε
  obtain ⟨⟨hOK, hl1, hlk, hML, hu, hu', hαβ, hcut⟩, hD, hA, hE, hN1, -⟩ := id hH
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hLaw := analytic_laws P.r P.TT hTTp.le
  have hcw : M.CutWord P l (wordP (List.ofFn Y)) := MAx3.F.cutWord_of hH c (List.ofFn Y) hB (by simpa using hN)
  obtain ⟨L', hL', -, -, hFC⟩ := model_frame_analytic P hOK l hl1 hlk
  have hLL := MAx3.F.level_unique P (DQ P) L' L hL' hML
  subst hLL
  have hFCw := hFC (Fin (List.ofFn Y).length) (wordP (List.ofFn Y)) hcw
  have hS := sites_admissible P (DQ P) hLaw l
  have hFr : ∀ w' : List ℝ, M.CutWord P l (wordP w') → IsFrame L' (ofWord L' (startM P (DQ P) l) (wordP w')) :=
    fun w' h => (hFC _ _ h).1
  set cs0 : Ix (Fin (List.ofFn Y).length) → M.Ty P → ℂ := fun e π => cs (M.x0 P l π) (M.qC P) (wordP (List.ofFn Y)) e
    with hcs0
  have hd : dRing P l L' Y = (wt L' : SlopeTestRemainingChoices (Fin (List.ofFn Y).length) (A P (DQ P))) ^ (List.ofFn Y).length *
      Matrix.diagonal (fun e => kap P (DQ P) (cs0 e)) := by
    unfold dRing frW
    rw [hFCw.2.2.1]
  have hm : (List.ofFn Y).length + (List.ofFn Y).length ≤ 2 * Ntot + 2 := by rw [List.length_ofFn]; omega
  have hU : ∀ e, (∑ e', dRing P l L' Y e e' * gRing P l L' Y e') =
      (L'.ζ * L'.ζb * L'.GGi) ^ (List.ofFn Y).length * kap P (DQ P) (cs0 e) * gRing P l L' Y e := fun e => by
    rw [hd]; exact MAx3.PG.d_g_sum hTTp hML hLaw cs0 (gRing P l L' Y) e
  have hT : (∑ e, ∑ e', star (gRing P l L' Y e) * dRing P l L' Y e e' * gRing P l L' Y e') =
      ∑ e, star (gRing P l L' Y e) * ((L'.ζ * L'.ζb * L'.GGi) ^ (List.ofFn Y).length * kap P (DQ P) (cs0 e) * gRing P l L' Y e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hU e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ => by rw [mul_assoc]
  have hg : ∀ e, gRing P l L' Y e ∈ NFD L' (List.ofFn Y).length := fun e =>
    normal_form_two_le_degree hML hLaw _ (gRw_NF hML hLaw hS hFr (List.ofFn Y) hcw e)
  have hχ : admitted (MAx3.PG.chi c ε) := admissible_cutoff c hε

  have hL1 : ipA P (actA P (∑ e, ∑ e', star (gRing P l L' Y e) * dRing P l L' Y e e' * gRing P l L' Y e') (chiJ P j c ε))
      (chiJ P j c ε) = ipA P (actA P (Ph P (MAx3.PG.chi c ε) * (∑ e, ∑ e', star (gRing P l L' Y e) * dRing P l L' Y e e' *
        gRing P l L' Y e') * Ph P (MAx3.PG.chi c ε)) j) j := by
    rw [chiJ_Ph, mul_one, ← MAx3.F.actA_mul]
    have hs : CF (Ph P (MAx3.PG.chi c ε)) _ := cf_Ph hχ.1
    have hsa : star (Ph P (MAx3.PG.chi c ε)) * ((∑ e, ∑ e', star (gRing P l L' Y e) * dRing P l L' Y e e' *
        gRing P l L' Y e') * Ph P (MAx3.PG.chi c ε)) ∈ Z P L' ((List.ofFn Y).length + (List.ofFn Y).length) := by rw [star_Ph, ← mul_assoc]; exact hz
    obtain ⟨SeriesExist, hSB1⟩ : ∃ C, SAB (1 : A P (DQ P)) C := ⟨1, SAB_one⟩
    obtain ⟨-, -, e1⟩ := multAdj hTTp hML hLaw hD hSB1 hs (W := []) (by simp) (by simp) (k := (List.ofFn Y).length + (List.ofFn Y).length) hm hsa
    simp only [List.prod_nil, mul_one, one_mul, star_one, MAx2.R2.act_one] at e1
    rw [e1, star_Ph, ← mul_assoc]

  have hR1 : ∑ e, ipA P (actA P (∑ e', dRing P l L' Y e e' * gRing P l L' Y e') (chiJ P j c ε))
      (actA P (gRing P l L' Y e) (chiJ P j c ε)) = ipA P (actA P (Ph P (MAx3.PG.chi c ε) * (∑ e, ∑ e', star (gRing P l L' Y e) *
        dRing P l L' Y e e' * gRing P l L' Y e') * Ph P (MAx3.PG.chi c ε)) j) j := by
    have hq : ∀ e, QA L' j ((L'.ζ * L'.ζb * L'.GGi) ^ (List.ofFn Y).length * kap P (DQ P) (cs0 e) * gRing P l L' Y e * Ph P (MAx3.PG.chi c ε))
        (gRing P l L' Y e * Ph P (MAx3.PG.chi c ε)) := fun e =>
      QA_NF hTTp hML hLaw hD hA hm (hsa_U hTTp hML hLaw (cs0 e) hχ (hg e)) hχ (hg e)
    have step : ∀ e, ipA P (actA P (∑ e', dRing P l L' Y e e' * gRing P l L' Y e') (chiJ P j c ε))
        (actA P (gRing P l L' Y e) (chiJ P j c ε)) =
        ipA P (actA P (star (gRing P l L' Y e * Ph P (MAx3.PG.chi c ε)) *
          ((L'.ζ * L'.ζb * L'.GGi) ^ (List.ofFn Y).length * kap P (DQ P) (cs0 e) * gRing P l L' Y e * Ph P (MAx3.PG.chi c ε))) j) j := by
      intro e
      rw [chiJ_Ph, mul_one, ← MAx3.F.actA_mul, ← MAx3.F.actA_mul, hU e]
      exact (hq e).2.2
    rw [Finset.sum_congr rfl fun e _ => step e, ← ipA_sum_left _ _ _ fun e _ => (hq e).2.1, ← actA_finsum]
    congr 2
    rw [hT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [star_mul, star_Ph]
    simp only [mul_assoc]
  unfold formFdF formDF
  rw [hL1, hR1]
end Formalism.FourierDecayAlt.P
