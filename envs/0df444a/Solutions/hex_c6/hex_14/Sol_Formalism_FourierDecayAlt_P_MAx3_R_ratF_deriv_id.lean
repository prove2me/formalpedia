-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.ratF_deriv_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:39:33.328572+00:00
-- url     : https://prove2.me/submissions/e90bbeb0-8870-40e0-9bd5-e9c0bc555962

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
import Theorems.hex_a5.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx3_R_hasDerivAt_ratioLin
import Theorems.hex_37.hex_f6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ratF_pf
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Finset
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (s t : Finset ℕ) (a b : ℕ → ℝ) (hcard : s.card = t.card + 1) (hinj : Set.InjOn b t)
    (T : ℝ) (ha : ∀ i ∈ s, T ≠ a i) (hb : ∀ j ∈ t, T ≠ b j) :
    1 + ∑ j ∈ t, resA s t a b j / (T - b j) ^ 2 =
      ratF s t a b T * (∑ i ∈ s, 1 / (T - a i) - ∑ j ∈ t, 1 / (T - b j)) := by
  obtain ⟨c0, hpf⟩ := ratF_pf s t a b hcard hinj
  have h1 := hasDerivAt_ratioLin s t a b T ha hb
  have hpfd : HasDerivAt (fun T => T + c0 - ∑ j ∈ t, resA s t a b j / (T - b j))
      (1 + ∑ j ∈ t, resA s t a b j / (T - b j) ^ 2) T := by
    have hj' : ∀ j ∈ t, HasDerivAt (fun T => resA s t a b j / (T - b j)) (-(resA s t a b j / (T - b j) ^ 2)) T := by
      intro j hj
      have hne : T - b j ≠ 0 := sub_ne_zero.2 (hb j hj)
      have := ((hasDerivAt_id T).sub_const (b j)).inv hne
      have h2 := this.const_mul (resA s t a b j)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp only [id]; field_simp
      · exact Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv]
    have hs : HasDerivAt (fun T => ∑ j ∈ t, resA s t a b j / (T - b j))
        (∑ j ∈ t, -(resA s t a b j / (T - b j) ^ 2)) T := by
      have hsum := HasDerivAt.sum (u := t) hj'
      have e : (∑ j ∈ t, fun T => resA s t a b j / (T - b j)) = fun T => ∑ j ∈ t, resA s t a b j / (T - b j) := by
        funext T; simp [Finset.sum_apply]
      rw [e] at hsum; exact hsum
    have := ((hasDerivAt_id T).add_const c0).sub hs
    refine this.congr_deriv ?_
    simp [sum_neg_distrib]
  have hopen : IsOpen {x : ℝ | ∀ j ∈ t, x ≠ b j} := by
    have : {x : ℝ | ∀ j ∈ t, x ≠ b j} = ⋂ j ∈ t, {x | x ≠ b j} := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun j _ => isOpen_ne
  have heq : (fun T => T + c0 - ∑ j ∈ t, resA s t a b j / (T - b j)) =ᶠ[nhds T]
      (fun T => (∏ i ∈ s, (T - a i)) / ∏ j ∈ t, (T - b j)) := by
    filter_upwards [hopen.mem_nhds hb] with x hx
    rw [← ratF, hpf x hx]
  have h3 := hpfd.congr_of_eventuallyEq heq.symm
  exact (h3.unique h1).trans rfl
end Formalism.FourierDecayAlt.P.MAx3.R
