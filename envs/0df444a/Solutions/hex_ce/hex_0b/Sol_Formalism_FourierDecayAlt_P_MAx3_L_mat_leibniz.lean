-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.mat_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:04:04.785294+00:00
-- url     : https://prove2.me/submissions/80b8510e-81da-4fdb-a229-e25a77d891da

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
import Theorems.hex_f1.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_L_pr_leibniz
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.L
theorem _root_.solution (X : ℂ → A P (DQ P)) (y : ℂ) (σ : ℝ) (d : ℕ) (a : ℕ → A P (DQ P))
    (hpoly : ∀ t, X (y + t) = ∑ k ∈ Finset.range (d + 1), t ^ k • a k)
    (hconj : ∀ s : ℝ, G.Gs P (-s) * X y * G.Gs P s = X (y + ((σ * s : ℝ) : ℂ)))
    (hmem1 : ∀ π π', (X y π π').1 ∈ okSub P) (hmem2 : ∀ k π π', (a k π π').2.unop ∈ okSub P)
    (φ : ℝ → ℝ) (hφ : LE.SmoothLog φ) :
    X y * sc P (DQ P) (Fq P φ 0) = ∑ p ∈ Finset.range (d + 1), sc P (DQ P) (Fq P φ p) * (((σ : ℂ) ^ p) • a p) := by
  ext π π'
  have hx := pr_leibniz P (X y π π') (fun k => a k π π') d σ (hmem1 π π') (fun k => hmem2 k π π') (fun s => by
    have h := congrArg (fun M : A P (DQ P) => M π π') (hconj s)
    simp only [hpoly] at h
    simpa [G.Gs, sc, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sum_apply,
      Matrix.smul_apply, G.GpD, mul_assoc] using h) φ hφ
  simp only [sc, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.sum_apply, Matrix.diagonal_mul, Matrix.smul_apply]
  exact hx
end Formalism.FourierDecayAlt.P.MAx3.L
