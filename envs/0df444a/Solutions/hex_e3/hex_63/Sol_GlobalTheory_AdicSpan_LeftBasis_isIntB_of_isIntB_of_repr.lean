-- Prove2me | solution 1 for GlobalTheory.AdicSpan.LeftBasis.isIntB_of_isIntB_of_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:10.213662+00:00
-- url     : https://prove2.me/submissions/ca9af99e-f5c6-4a9c-a4fa-c5317b199c5c

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_c0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyAdicIntegralSpanClosedMulStar
import Definitions.hex_fe.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBoxLatticesProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f4.hex_f0.Thm_GlobalTheory_AdicSpan_eq_sum_tmul
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_AdicSpan_repr_tmul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AdicSpan GlobalTheory.AdicSpan.LeftBasis
namespace GlobalTheory.AdicSpan.LeftBasis
theorem _root_.solution {M : Type} [Ring M] [Algebra ℚ M] {κ κ' : Type} [Fintype κ']
    (b : Module.Basis κ ℚ M) (b' : Module.Basis κ' ℚ M) (v : HeightOneSpectrum ℤ)
    (h : ∀ k' k, algebraMap ℚ (v.adicCompletion ℚ) (b.repr (b' k') k) ∈ v.adicCompletionIntegers ℚ)
    (y : v.adicCompletion ℚ ⊗[ℚ] M) (hy : IsIntB v b' y) : IsIntB v b y := by
  intro k
  rw [eq_sum_tmul b' v y, map_sum, Finsupp.finset_sum_apply]
  refine sum_mem fun k' _ => ?_
  rw [repr_tmul_apply]
  exact mul_mem (hy k') (h k' k)
end GlobalTheory.AdicSpan.LeftBasis
