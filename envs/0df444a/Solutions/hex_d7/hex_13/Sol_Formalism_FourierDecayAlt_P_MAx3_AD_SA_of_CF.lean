-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.SA_of_CF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:10:26.316934+00:00
-- url     : https://prove2.me/submissions/9383b630-5753-459e-8a2e-fbb3629e9614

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
import Theorems.hex_fd.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx3_F_star_sc
import Theorems.hex_e2.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_F_act_sc
import Theorems.hex_9a.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_star_sc
import Theorems.hex_a9.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_sc
import Theorems.hex_cf.hex_04.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_evQ_mul
import Theorems.hex_d9.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_sc
import Theorems.hex_cb.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_star_sc
import Theorems.hex_45.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx1_star_sc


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
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {x : A P (DQ P)} {g : Qp P.r P.TT → ℂ} (hx : CF x g) :
    SA x (fun q => Matrix.diagonal fun _ => g q) := by
  obtain ⟨F, Fb, rfl, h1, h2⟩ := hx
  refine ⟨fun f q π => ?_, fun f q π => ?_⟩ <;> dsimp only
  · rw [MAx2.R2.act_sc, Finset.sum_eq_single π (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul])
      (by simp), Matrix.diagonal_apply_eq, ← h1 q]
    show evQ P (asS P F * f π) q = _
    rw [MAx2.Jet.evQ_mul]
  · rw [MAx2.R2.star_sc, MAx2.R2.act_sc, Finset.sum_eq_single π (fun b _ hb => by
      rw [Matrix.diagonal_apply_ne _ hb, map_zero, zero_mul]) (by simp), Matrix.diagonal_apply_eq, ← h2 q]
    show evQ P (asS P Fb * f π) q = _
    rw [MAx2.Jet.evQ_mul]
end Formalism.FourierDecayAlt.P.MAx3.AD
