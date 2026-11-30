-- Prove2me | solution 1 for GlobalTheory.Glue.SiegLoc.coeff_mul_finsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:17:16.474824+00:00
-- url     : https://prove2.me/submissions/5ffdddc6-89b6-407c-899c-9b36587a4813

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.SiegLoc
theorem _root_.solution (C D : HahnSeries ℤ Ω) (r : ℤ) :
    (C * D).coeff r = ∑ᶠ i : ℤ, C.coeff i * D.coeff (r - i) := by
  classical
  rw [HahnSeries.coeff_mul, finsum_eq_sum_of_support_subset
    (s := (Finset.addAntidiagonal C.isPWO_support D.isPWO_support r).image Prod.fst)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      replace hij := Finset.mem_addAntidiagonal.1 hij
      rw [← hij.2.2, add_sub_cancel_left]
    · intro a ha b hb hab
      replace ha := Finset.mem_addAntidiagonal.1 (Finset.mem_coe.1 ha)
      replace hb := Finset.mem_addAntidiagonal.1 (Finset.mem_coe.1 hb)
      refine Prod.ext hab ?_
      have := ha.2.2.trans hb.2.2.symm
      rw [hab] at this
      exact add_left_cancel this
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨(i, r - i), Finset.mem_addAntidiagonal.2 ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi, by simp⟩, rfl⟩
end GlobalTheory.Glue.SiegLoc
