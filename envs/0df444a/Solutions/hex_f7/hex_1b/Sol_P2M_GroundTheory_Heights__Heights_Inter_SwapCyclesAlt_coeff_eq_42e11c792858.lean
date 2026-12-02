-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_coeff_eq_42e11c792858
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:54:59.386071+00:00
-- url     : https://prove2.me/submissions/de080f6e-b537-4267-b2fe-c38c277729ca

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_6f.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_isRelevant_of_le_9723e06f73a7
import Theorems.hex_80.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_not_mem_of_mem_divSupp_cec28e66e1a5
import Theorems.hex_e2.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_eq_zero_of_not_3b80e06fec17
import Theorems.hex_47.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_sum_eq_finsum_ad49380098f7
import Theorems.hex_08.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_isRelevant_of_le
import Theorems.hex_70.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_sum_eq_finsum
import Theorems.hex_1d.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_sum_eq_zero_of_not
import Theorems.hex_d6.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_map_eq_zero_iff
import Theorems.hex_09.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_maximalIdeal_mem_minimalPrimes
import Theorems.hex_75.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_ringKrullDim_eq_two
import Theorems.hex_f4.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_exists_prime_comap_atPrime_quot
import Theorems.hex_c9.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_isLocData_atPrime_quot
import Theorems.hex_0f.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_length_quot_ne_top_of_mem_minimalPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
theorem _root_.solution (hlen2 : LocalLengthMultiplicativity.{0}) {P U : Ideal (MRing ι)} [P.IsPrime] {s s' : MRing ι}
    {m : ℕ} (hP : ringKrullDim (MRing ι ⧸ P) = ((m + 2 : ℕ) : WithBot ℕ∞)) (hs : s ∉ P)
    (hs' : s' ∉ P) (hnc : ∀ W, W ∈ divSupp P s → W ∉ divSupp P s') :
    ∑ W ∈ (divSupp_finite P s).toFinset, divCycle P s W * divCycle W s' U =
      ∑ W ∈ (divSupp_finite P s').toFinset, divCycle P s' W * divCycle W s U := by
  classical
  have hnc' : ∀ W, W ∈ divSupp P s' → W ∉ divSupp P s := fun W hW h => hnc W h hW
  by_cases hU : IsRelevant U ∧ U ∈ (P ⊔ Ideal.span {s} ⊔ Ideal.span {s'}).minimalPrimes
  · obtain ⟨hUr, hUm⟩ := hU
    haveI : U.IsPrime := hUm.1.1
    have hPU : P ≤ U := le_sup_left.trans (le_sup_left.trans hUm.1.2)
    haveI : (U.map (Ideal.Quotient.mk P)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPU)
    have hUm' : U ∈ (P ⊔ Ideal.span {s'} ⊔ Ideal.span {s}).minimalPrimes := by
      rwa [sup_right_comm]
    have h := isLocData_atPrime_quot P U hPU
    have hex : ∀ Q : Ideal (MRing ι), Q.IsPrime → P ≤ Q → Q ≤ U →
        ∃ p : Ideal (Localization.AtPrime (U.map (Ideal.Quotient.mk P))), p.IsPrime ∧
          p.comap (algebraMap (MRing ι) _) = Q :=
      fun Q hQ hVQ hQZ => exists_prime_comap_atPrime_quot P U Q hQ hVQ hQZ
    have hdim := h.ringKrullDim_eq_two hPU hex hs hUm
      (fun W hW hWU => not_mem_of_mem_divSupp hs' hnc ⟨hW, isRelevant_of_le hUr hWU⟩)
    have hlen := length_quot_ne_top_of_mem_minimalPrimes _
      (h.maximalIdeal_mem_minimalPrimes (hex U inferInstance hPU le_rfl) hUm)
    have key := (hlen2 _ _ _ hdim (fun e => hs ((h.map_eq_zero_iff hPU s).mp e))
      (fun e => hs' ((h.map_eq_zero_iff hPU s').mp e)) hlen).2.2
    have e : ((∑ W ∈ (divSupp_finite P s).toFinset, divCycle P s W * divCycle W s' U : ℕ) : ℕ∞) =
        ((∑ W ∈ (divSupp_finite P s').toFinset, divCycle P s' W * divCycle W s U : ℕ) : ℕ∞) := by
      rw [sum_eq_finsum h hPU hex hUr hUm hs, sum_eq_finsum h hPU hex hUr hUm' hs']
      exact key
    exact_mod_cast e
  · rw [sum_eq_zero_of_not hP hs hs' hnc hU,
      sum_eq_zero_of_not hP hs' hs hnc' (by rwa [sup_right_comm])]
end GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
