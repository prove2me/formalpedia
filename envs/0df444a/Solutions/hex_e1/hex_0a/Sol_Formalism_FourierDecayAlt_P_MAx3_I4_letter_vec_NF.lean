-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.letter_vec_NF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:13:38.378167+00:00
-- url     : https://prove2.me/submissions/d976bed6-04ad-4291-904a-f6320236f0cd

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
import Theorems.hex_2d.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx3_H_letterA
import Theorems.hex_cc.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_letterR
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hyp_model
import Theorems.hex_f2.hex_a8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_base_mul_normal_form
import Theorems.hex_78.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_letter_entry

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable (P : M.Par)
variable {P} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution {N : ℕ} (y₁ y₂ : ℂ) (E : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (hE : E ∈ UB L (Fin N))
    (𝒳 : Ix (Fin N) → A P (DQ P)) (h𝒳 : ∀ e, 𝒳 e ∈ NormalFormTwo L (SB L) N N) (b : Bool) (e : Ix (Fin N)) :
    ∑ e', (if b then io (L.Dbi * L.R0 y₂) + E * io (L.Di * L.Ahat y₁) else io (L.Di * L.Ahat y₁) :
      SlopeTestRemainingChoices (Fin N) (A P (DQ P))) e e' * 𝒳 e' ∈ NormalFormTwo L (SB L) (N + 1) (N + 1) := by
  have hS := hyp_model hL hLaw
  refine Submodule.sum_mem _ fun e' _ => ?_
  rw [letter_entry hL hLaw]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    split_ifs
    · exact letterA hS y₁ (h𝒳 e')
    · rw [zero_mul]; exact Submodule.zero_mem _
  · simp only [if_true, add_mul]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs
      · exact letterR hS y₂ (h𝒳 e')
      · rw [zero_mul]; exact Submodule.zero_mem _
    · rw [mul_assoc]; exact base_mul_normal_form (hE e e') (letterA hS y₁ (h𝒳 e'))
end Formalism.FourierDecayAlt.P.MAx3.I4
