-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.ptMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:17.008721+00:00
-- url     : https://prove2.me/submissions/3ff835d3-aaca-491a-aec8-298a6a88a47d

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
import Theorems.hex_65.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_smooth
import Theorems.hex_8c.hex_6e.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_mul
import Theorems.hex_21.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_pointwise
import Theorems.hex_67.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_const_mem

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution {N : ℕ} (b c : SlopeTestRemainingChoices (Fin N) (A P (DQ P))) (hb : b ∈ G.BlockMatrixAlgebra P (Fin N)) (hc : c ∈ G.BlockMatrixAlgebra P (Fin N))
    (q : Qp P.r P.TT) (i k : Iota P N) :
    ptMat P (b * c) q i k = ∑ j, ptMat P b q i j * ptMat P c q j k := by
  classical
  let U : Qp P.r P.TT → Iota P N → ℂ := fun _ i' => if i' = k then 1 else 0
  have hU : ∀ i', (fun q => U q i') ∈ smSub P.r P.TT := fun i' => const_mem P _
  have h1 := G.apply_matrix_pointwise P (b * c) (mul_mem hb hc) U hU q i
  rw [G.apply_matrix_mul, G.apply_matrix_pointwise P b hb _ (fun i' => G.apply_matrix_smooth P c U i') q i] at h1
  simp only [U, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G.apply_matrix_pointwise P c hc U hU q j]
  simp [U]
end Formalism.FourierDecayAlt.P.MAx3.NF
