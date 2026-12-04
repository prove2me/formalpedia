-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiConnection.not_dvd_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:23:15.330136+00:00
-- url     : https://prove2.me/submissions/a12d3a10-11d3-4368-8d52-9f59de4ceb3a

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
import Theorems.hex_91.hex_f8.Thm_Formalism_L2_AlgTh_XiConnection_trace_eq
import Theorems.hex_03.hex_7f.Thm_Formalism_L2_AlgTh_XiConnection_diff_sq
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_f5.hex_c6.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_diff_sq
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm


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
namespace Formalism.L2.AlgTh.XiConnection
theorem _root_.solution {d p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬ p ∣ d) (m k : ℤ)
    (hππ : ((m : ℂ) + k * omegaK d) * conj ((m : ℂ) + k * omegaK d) = p) : ¬ (p : ℤ) ∣ 2 * m + k := by
  have hC : (((2 * m + k : ℤ) : ℂ)) ^ 2 - 4 * (p : ℂ) = -((d * k ^ 2 : ℤ) : ℂ) := by
    rw [← trace_eq d m k, ← hππ, ← diff_sq d m k]
    ring
  have hZ : (2 * m + k) ^ 2 - 4 * (p : ℤ) = -(d * k ^ 2) := by exact_mod_cast hC
  intro hdvd
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1 : (p : ℤ) ∣ d * k ^ 2 := by
    have e : (d * k ^ 2 : ℤ) = 4 * p - (2 * m + k) ^ 2 := by linarith
    rw [e]
    exact dvd_sub (dvd_mul_left _ _) (dvd_pow hdvd two_ne_zero)
  rcases hP.dvd_or_dvd h1 with hd | hk
  · exact hpd (Int.natCast_dvd_natCast.mp hd)
  · obtain ⟨a, ha⟩ := hdvd
    obtain ⟨b, hb⟩ := hP.dvd_of_dvd_pow hk
    rw [ha, hb] at hZ
    have e2 : (p : ℤ) * ((p : ℤ) * (a ^ 2 + d * b ^ 2)) = (p : ℤ) * 4 := by linear_combination hZ
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e3 := mul_left_cancel₀ hp0 e2
    have h4 : (p : ℤ) ∣ 4 := ⟨_, e3.symm⟩
    have h4' : p ∣ 2 ^ 2 := by exact_mod_cast h4
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h4'))
end Formalism.L2.AlgTh.XiConnection
