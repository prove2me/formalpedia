-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.ins_last_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:10:59.134269+00:00
-- url     : https://prove2.me/submissions/3769a1b5-cad9-4da6-aa32-667d75b98743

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
import Theorems.hex_ac.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_snoc
import Theorems.hex_d9.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx3_F_eU_last_snoc
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_72.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_matrix_two_mem_sub
import Theorems.hex_67.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_mem_matSub
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_scalar_mem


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
variable {A : Type} [Ring A] {N : ℕ}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (M : M2 (SlopeTestRemainingChoices (Fin N) A)) (e e' : Ix (Fin N)) (c c' : Fin 2) :
    ins (Fin.last N) (M.map embM) (Fin.snoc (α := fun _ => Fin 2) e c) (Fin.snoc (α := fun _ => Fin 2) e' c') = M c c' e e' := by
  unfold ins
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply]
  simp only [sum_snoc, eU_last_snoc, embM_snoc, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single c (fun i _ hi => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e1 _ =>
    Finset.sum_eq_zero fun b _ => if_neg (fun h => hi h.1.symm)) (by simp)]
  rw [Finset.sum_eq_single c' (fun j _ hj => Finset.sum_eq_zero fun e1 _ => Finset.sum_eq_zero fun b _ => by
      by_cases h1 : c = c ∧ b = j ∧ e = e1
      · rw [if_pos h1, if_neg (fun h2 => hj (h1.2.1.symm.trans h2))]
      · rw [if_neg h1]) (by simp)]
  rw [Finset.sum_eq_single e (fun e1 _ he => Finset.sum_eq_zero fun b _ => if_neg (fun h => he h.2.2.symm)) (by simp)]
  rw [Finset.sum_eq_single c' (fun b _ hb => if_neg (fun h => hb h.2.1)) (by simp)]
  simp
end Formalism.FourierDecayAlt.P.MAx3.F
