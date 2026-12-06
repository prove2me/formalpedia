-- Prove2me | solution 1 for GlobalTheory.TorsionHeight.mu_pow_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:21:52.171042+00:00
-- url     : https://prove2.me/submissions/f4a1c698-f824-4681-9c3e-9d05026812b4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodic
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameter
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaEqProdSigmaStarSquareQuotient
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DuplicationFormulaMaxNormEqCpUnitDiscriminantStatement
import Definitions.hex_b3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeTranslateHalfPeriodSigmaStarPowEightMulEqStatement
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOne
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_TorsionHeight_mu_double
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_TorsionHeight_mu_two_tors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_two (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) : mu g (2 * v) = mu g v ^ 4 := by
  by_cases hv0 : v ∈ g.abelian₂
  · have h2 : 2 * v ∈ g.abelian₂ := by rw [two_mul]; exact add_mem hv0 hv0
    rw [mu, mu, if_pos h2, if_pos hv0, one_pow]
  by_cases h2v : 2 * v ∈ g.abelian₂
  · rw [mu, mu, if_pos h2v, if_neg hv0, mu_two_tors D p cc δ g hg v hv hv0 h2v]
  · rw [mu, mu, if_neg h2v, if_neg hv0, mu_double D p cc δ g hg v hv hv0 h2v]
end GlobalTheory.TorsionHeight
end
end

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
noncomputable section
open GlobalTheory GlobalTheory.TorsionHeight
theorem solution (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (k : ℕ) :
    mu g ((2 : ℂ) ^ k * v) = mu g v ^ (4 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : InRationalLattice g.abelian₂ ((2 : ℂ) ^ k * v) := by
      obtain ⟨m, hm, hmv⟩ := hv
      refine ⟨m, hm, ?_⟩
      rw [show (m : ℂ) * ((2 : ℂ) ^ k * v) = ((2 ^ k : ℕ) : ℤ) • ((m : ℂ) * v) by push_cast; ring]
      exact zsmul_mem hmv _
    rw [pow_succ, mul_comm ((2 : ℂ) ^ k) 2, mul_assoc, mu_two D p cc δ g hg _ hk, ih, ← pow_mul, pow_succ]
