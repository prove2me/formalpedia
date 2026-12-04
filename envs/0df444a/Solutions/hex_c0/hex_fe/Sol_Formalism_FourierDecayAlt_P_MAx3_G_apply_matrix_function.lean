-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.apply_matrix_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:14:43.60949+00:00
-- url     : https://prove2.me/submissions/3a7c84cb-7e7a-4975-85f2-7415aa024c79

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
import Theorems.hex_1a.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_evQ_toSm
import Theorems.hex_76.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_def
import Theorems.hex_3f.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx3_G_io_sc_entry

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution {N : ℕ} (g gb : SmQ P.r P.TT) (U : Qp P.r P.TT → Iota P N → ℂ)
    (hU : ∀ i, (fun q => U q i) ∈ smSub P.r P.TT) (q : Qp P.r P.TT) (i : Iota P N) :
    wordModuleApply P (io (sc P (DQ P) ((DQ P).fnP g gb))) U q i = evQ P g q * U q i := by
  rw [apply_matrix_def]
  simp only [io_sc_entry]
  rw [Finset.sum_eq_single (ixOf P N i).1]
  · rw [Finset.sum_eq_single (ixOf P N i).2]
    · rw [if_pos ⟨rfl, rfl⟩, iotaOf_ixOf]
      show evQ P g q * evQ P (toSm P fun q' => U q' i) q = _
      rw [evQ_toSm P (hU i)]
    · intro π' _ h; rw [if_neg (fun h' => h h'.2.symm)]; rfl
    · simp
  · intro e' _ h
    refine Finset.sum_eq_zero fun π' _ => ?_
    rw [if_neg (fun h' => h h'.1.symm)]; rfl
  · simp
end Formalism.FourierDecayAlt.P.MAx3.G
