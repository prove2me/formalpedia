-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiConnection.dvd_of_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:44:55.174557+00:00
-- url     : https://prove2.me/submissions/51fab18c-0bbd-433b-a299-72078f4811e2

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_67.hex_44.Thm_Formalism_L2_AlgTh_XiConnection_norm_p_lt
import Theorems.hex_a9.hex_1f.Thm_Formalism_L2_Th1_GD_CharacterSeparation_norm_p_lt
import Theorems.hex_68.hex_05.Thm_Formalism_L2_Th1_Top_CalcPAux_norm_p_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiConnection
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.AlgTh.XiConnection
theorem _root_.solution (T : ℤ) (h : ‖(T : ℂ_[p])‖ < 1) : (p : ℤ) ∣ T := by
  by_contra hT
  obtain ⟨a, b, hab⟩ :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).irreducible).2 hT
  have h1 : ((a : ℂ_[p]) * (p : ℂ_[p]) + (b : ℂ_[p]) * (T : ℂ_[p])) = 1 := by exact_mod_cast hab
  have h2 := IsUltrametricDist.norm_add_le_max ((a : ℂ_[p]) * (p : ℂ_[p])) ((b : ℂ_[p]) * (T : ℂ_[p]))
  rw [h1, norm_one, norm_mul, norm_mul] at h2
  have h3 : ‖(a : ℂ_[p])‖ * ‖(p : ℂ_[p])‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ a)) norm_p_lt
  have h4 : ‖(b : ℂ_[p])‖ * ‖(T : ℂ_[p])‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ b)) h
  exact absurd h2 (not_le.2 (max_lt h3 h4))
end Formalism.L2.AlgTh.XiConnection
