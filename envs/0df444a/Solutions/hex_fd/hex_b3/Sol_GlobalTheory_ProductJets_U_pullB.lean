-- Prove2me | solution 1 for GlobalTheory.ProductJets.U_pullB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:20.386021+00:00
-- url     : https://prove2.me/submissions/3573d3f5-96dd-4901-b869-a7e85c88ccb7

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBoundStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Theorems.hex_fa.hex_14.Thm_GlobalTheory_ProductJets_Hf_sum
import Theorems.hex_3e.hex_b9.Thm_GlobalTheory_ProductJets_coordL_apply
import Theorems.hex_91.hex_01.Thm_GlobalTheory_ProductJets_coordL_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProductJets
variable {D : D7}
theorem solution (h : TraceMapNormalisation D) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {a d r : ℕ}
    {b : Fin r → Matrix (Fin d) (Fin a) D.host.E} (hb : Orthonormal D b) (c : Fin r → ℂ) (g : ℂ → ℂ) :
    U D (tor0 D cc δ) (∑ k, c k • embV D (tor0 D cc δ) (b k)) (pullB D (tor0 D cc δ) b g) =
      fun z => ∏ j, U1 (lamOf D cc δ) (c j) g (coordL (tor0 D cc δ) b j z) := by
  funext z
  unfold U U1 pullB
  rw [Hf_sum, Hf_sum, Finset.prod_mul_distrib, ← Complex.exp_sum]
  simp only [← coordL_apply, map_add, coordL_sum h cc δ hb]
  congr 2
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, tor0]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
