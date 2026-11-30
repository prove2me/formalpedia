-- Prove2me | solution 1 for GlobalTheory.InertTrivial.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:56:36.922787+00:00
-- url     : https://prove2.me/submissions/6fb35216-ca5c-4eee-ac7e-361833c748fd

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjInvolutiveAndExistsHalfIdempotent
import Definitions.hex_d3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIdeleGenerator
import Definitions.hex_db.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNormStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_a4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimeNatCastMem
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTrivialAtInertPrimes
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IdealIdele_exists_idele_generator
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open GlobalTheory GlobalTheory.InertTrivial
variable (D : D7)
namespace GlobalTheory.InertTrivial
theorem _root_.solution (B : Ideal (𝓞 D.host.E)) (hB : B ≠ ⊥) : ∃ y, Gen D B y := by
  obtain ⟨y, h1, k, b, w, hb, hw, e⟩ := GlobalTheory.IdealIdele.exists_idele_generator D B hB
  have hy : (y : AE D) ∈ OhE D := by
    rw [e]; exact sum_mem fun i _ => mul_mem (VacMove.inc_int D _) (hw i)
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, h1 c hc⟩, Subtype.ext ?_⟩
    change ((y⁻¹ : (AE D)ˣ) : AE D) * inc D (c : D.host.E) * y = inc D (c : D.host.E)
    rw [mul_right_comm, Units.inv_mul, one_mul]
  · rw [Ideal.span_singleton_le_iff_mem]
    have : (⟨y, hy⟩ : OhE D) = ∑ i, intInc D (b i) * ⟨w i, hw i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      exact e
    rw [this]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hb i))
end GlobalTheory.InertTrivial
