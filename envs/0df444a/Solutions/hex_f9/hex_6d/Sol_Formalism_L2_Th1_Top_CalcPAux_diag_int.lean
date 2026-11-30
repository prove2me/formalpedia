-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.diag_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:26.302208+00:00
-- url     : https://prove2.me/submissions/e360389d-fa96-4bf4-9452-1a059533e36e

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_1d.hex_77.Thm_Formalism_L2_Th1_Top_CalcPAux_ne_zero_of_norm
import Theorems.hex_4f.hex_59.Thm_Formalism_L2_Th1_Top_CalcPAux_inv_int_mem
import Theorems.hex_bc.hex_ce.Thm_Formalism_L2_Th1_Top_CalcPAux_sum_mem
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CalcPAux
variable {p : ℕ} [Fact p.Prime]
variable (dK : ℕ) (ι : ℂ ≃+* ℂ_[p])
variable {dK}
namespace Formalism.L2.Th1.Top.CalcPAux
theorem _root_.solution (hmod : dK % 4 = 3) (h2 : p ≠ 2) {a : ℂ_[p]} (ha : (a, a) ∈ OO ι hmod) :
    a ∈ Zc p := by
  have h := sum_mem ι hmod ha
  have h2' : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  have hi := inv_int_mem h2'
  have h0 : ((2 : ℤ) : ℂ_[p]) ≠ 0 := ne_zero_of_norm (normZ_one h2')
  have e : a = ((2 : ℤ) : ℂ_[p])⁻¹ * (a + a) := by
    field_simp
    push_cast
    ring
  rw [e]
  exact (Zc p).mul_mem hi h
end Formalism.L2.Th1.Top.CalcPAux
