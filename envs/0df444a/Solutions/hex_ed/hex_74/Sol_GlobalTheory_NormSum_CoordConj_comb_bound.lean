-- Prove2me | solution 1 for GlobalTheory.NormSum.CoordConj.comb_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:36:25.336857+00:00
-- url     : https://prove2.me/submissions/c9c6813d-66e1-4885-94c8-989ad48cac4a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_02.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinearStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
import Definitions.hex_a5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuumStatement
import Definitions.hex_4c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumTranslateConjugateJetBoundStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_c4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBound
import Theorems.hex_a1.hex_6a.Thm_GlobalTheory_NormSum_CoordConj_cj_coe
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.CoordConj
namespace GlobalTheory.NormSum.CoordConj
theorem _root_.solution {ι : Type} [Fintype ι] (ρ : Qbar →ₐ[ℚ] ℂ) (r : ι → Qbar) (t : ι → ℂ) (S M : ℝ) (hM : 0 ≤ M)
    (hr : (∑ i, ‖ρ (r i)‖) ^ 2 ≤ S) (ht : ∀ i, t i ∈ Qbar ∧ ‖cj Qbar ρ (t i)‖ ^ 2 ≤ M) :
    ∑ i, (r i : ℂ) * t i ∈ Qbar ∧ ‖cj Qbar ρ (∑ i, (r i : ℂ) * t i)‖ ^ 2 ≤ S * M := by
  have e : ∑ i, (r i : ℂ) * t i = ((∑ i, r i * ⟨t i, (ht i).1⟩ : Qbar) : ℂ) := by
    push_cast
    rfl
  refine ⟨e ▸ SetLike.coe_mem _, ?_⟩
  rw [e, cj_coe, map_sum]
  have h1 : ∀ i, ‖ρ ⟨t i, (ht i).1⟩‖ ≤ Real.sqrt M := fun i => by
    rw [← cj_coe]
    exact Real.le_sqrt_of_sq_le (ht i).2
  have h2 : ‖∑ i, ρ (r i * ⟨t i, (ht i).1⟩)‖ ≤ (∑ i, ‖ρ (r i)‖) * Real.sqrt M := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (h1 i) (norm_nonneg _)
  calc _ ≤ ((∑ i, ‖ρ (r i)‖) * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (∑ i, ‖ρ (r i)‖) ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hM]
    _ ≤ S * M := mul_le_mul_of_nonneg_right hr hM
end GlobalTheory.NormSum.CoordConj
