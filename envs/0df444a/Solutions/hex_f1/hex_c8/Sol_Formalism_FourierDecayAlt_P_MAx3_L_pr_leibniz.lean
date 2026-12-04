-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.L.pr_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:37.047156+00:00
-- url     : https://prove2.me/submissions/e7fbdd5a-03d2-47cc-9403-deb1e4aa352a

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
import Theorems.hex_05.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx3_L_psnd_mul
import Theorems.hex_8d.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx3_L_psnd_sum
import Theorems.hex_42.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_L_psnd_smul
import Theorems.hex_10.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx3_L_fst_leib
import Theorems.hex_b7.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_L_snd_leib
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
theorem _root_.solution (x : (DQ P).Pr) (c : ℕ → (DQ P).Pr) (d : ℕ) (σ : ℝ)
    (hx1 : x.1 ∈ okSub P) (hc2 : ∀ k, (c k).2.unop ∈ okSub P)
    (hconj : ∀ s : ℝ, (DQ P).fnP (G.Gpow P (-s)) (G.Gpow P (-s)) * x * (DQ P).fnP (G.Gpow P s) (G.Gpow P s) =
      ∑ k ∈ Finset.range (d + 1), (((σ * s : ℝ) : ℂ) ^ k) • c k)
    (φ : ℝ → ℝ) (hφ : LE.SmoothLog φ) :
    x * Fq P φ 0 = ∑ p ∈ Finset.range (d + 1), Fq P φ p * (((σ : ℂ) ^ p) • c p) := by
  refine Prod.ext ?_ (MulOpposite.unop_injective ?_)
  · apply LinearMap.ext; intro f
    refine (fst_leib P x c d σ hx1 hconj φ hφ (asS P f)).trans ?_
    rw [G.pfst_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun p _ => rfl
  · apply LinearMap.ext; intro f
    have := snd_leib P x c d σ hc2 hconj φ hφ (asS P f)
    have term : ∀ p, (Fq P φ p * (((σ : ℂ) ^ p) • c p)).2.unop f =
        ((σ : ℂ) ^ p) • (c p).2.unop (Phi P φ p * asS P f) := by
      intro p; rw [psnd_mul, psnd_smul, map_pow, Complex.conj_ofReal]; rfl
    refine this.trans ?_
    rw [psnd_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun p _ => (term p).symm
end Formalism.FourierDecayAlt.P.MAx3.L
