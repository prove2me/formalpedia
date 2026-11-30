-- Prove2me | solution 1 for GlobalTheory.EvenTheta.Param.X_mul_ePhi1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:06:09.391058+00:00
-- url     : https://prove2.me/submissions/2f9e0fe6-fe67-48dd-8d4a-dbadeeae5917

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_28.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeriStatement
import Definitions.hex_a0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeierstrassPFormalGroupLogUniformisesStatement
import Definitions.hex_43.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsWeierstrassPSeriesStatement
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_EvenTheta_Param_constantCoeff_l
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.Param
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EvenTheta.Param
theorem _root_.solution (g : GL3Theta.G1 p) (S : PowerSeries ℂ_[p]) (hS : GL3Theta.ser1 g.lam (sgStar g.abelian₂) = X * S) :
    X * ePhi1 g.lam g.abelian₂ g.C g.wq = g.l * subst (C ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * g.l) S := by
  have hl0 := constantCoeff_l g
  have hel : HasSubst (C ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * g.l) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_mul, hl0, mul_zero])
  have hS' : sgSer g.lam g.abelian₂ = X * S := hS
  ext n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hl0,
      constantCoeff_X, zero_mul, zero_mul]
  | succ n =>
    rw [coeff_succ_X_mul, ePhi1, coeff_mk, hS', ← C_eq_algebraMap, ← GL3Theta.G1.W, ← GL3Theta.G1.l,
      subst_mul hel, subst_X hel, mul_assoc, coeff_C_mul, inv_mul_cancel_left₀ (Units.ne_zero _)]
end GlobalTheory.EvenTheta.Param
