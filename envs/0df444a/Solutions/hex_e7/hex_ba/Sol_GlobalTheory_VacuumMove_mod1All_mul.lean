-- Prove2me | solution 1 for GlobalTheory.VacuumMove.mod1All_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:25:37.296863+00:00
-- url     : https://prove2.me/submissions/570117d9-1cad-41b6-914c-d2818c770077

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.VacuumMove
namespace GlobalTheory.VacuumMove
theorem _root_.solution {κ μ : ℂ} (hκ : Mod1All κ) (hμ : μ ^ 8 = 1) : Mod1All (κ * μ) := by
  obtain ⟨h1, h2⟩ := hκ
  have h3 : μ ∈ Qbar := by
    rw [mem_algebraicClosure_iff']
    exact IsIntegral.of_pow (n := 8) (by norm_num) (hμ ▸ isIntegral_one)
  refine ⟨mul_mem h1 h3, fun σ => ?_⟩
  have h4 : (⟨μ, h3⟩ : Qbar) ^ 8 = 1 := Subtype.ext hμ
  have h5 : ‖σ ⟨μ, h3⟩‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := 8) _ (by norm_num)
    rw [← map_pow, h4, map_one]
  change ‖σ (⟨κ, h1⟩ * ⟨μ, h3⟩)‖ = 1
  rw [map_mul, norm_mul, h2, h5, one_mul]
end GlobalTheory.VacuumMove
