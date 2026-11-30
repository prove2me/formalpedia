-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rRVal_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:40:59.425907+00:00
-- url     : https://prove2.me/submissions/11c3c0a0-29c9-49e6-b582-e93388e3b099

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
import Theorems.hex_c6.hex_55.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_valuation_prod
import Theorems.hex_45.hex_fd.Thm_Formalism_WindowSums_arc_WindowSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution : RRVal := by
  intro ℓ _ c hc0 hc a S η b
  dsimp only
  set J := (Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a) ∪
    Finset.Icc (1 - ((b : ℤ) + S)) ((a : ℤ) - b)).erase 0 with hJ
  have hne : ∀ j ∈ J, c j ≠ 0 := by
    intro j hj
    have h0 := Finset.ne_of_mem_erase hj
    have := (hc j 0 h0).1
    rwa [hc0, sub_zero] at this
  have hv : ∀ j ∈ J, (c j).valuation = padicValInt ℓ j := by
    intro j hj
    have h0 := Finset.ne_of_mem_erase hj
    have := (hc j 0 h0).2
    rwa [hc0, sub_zero, sub_zero] at this
  obtain ⟨hp, hval⟩ := valuation_prod J c hne
  refine ⟨hp, ?_⟩
  rw [hval, Finset.sum_congr rfl hv,
    ← Finset.sum_filter_add_sum_filter_not J (fun j => 1 - (η : ℤ) ≤ j ∧ j ≤ η + a), Nat.cast_add]
  have hA := Formalism.WindowSums.arc_WindowSum ℓ (1 - (η : ℤ)) (a + 2 * η) (η + a)
    (J.filter fun j => 1 - (η : ℤ) ≤ j ∧ j ≤ η + a)
    (by
      intro j hj
      simp only [hJ, Finset.mem_filter, Finset.mem_erase, Finset.mem_union, Finset.mem_Icc] at hj
      rw [Finset.mem_Ico]; push_cast; omega)
    (by
      intro hj
      simp only [hJ, Finset.mem_filter, Finset.mem_erase] at hj
      exact hj.1.1 rfl)
    (by
      intro j hj
      simp only [hJ, Finset.mem_filter, Finset.mem_erase, Finset.mem_union, Finset.mem_Icc] at hj
      rw [abs_le]; push_cast; constructor <;> omega)
  have hB := Formalism.WindowSums.arc_WindowSum ℓ (1 - ((b : ℤ) + S)) (a + S) (b + S)
    (J.filter fun j => ¬ (1 - (η : ℤ) ≤ j ∧ j ≤ η + a))
    (by
      intro j hj
      simp only [hJ, Finset.mem_filter, Finset.mem_erase, Finset.mem_union, Finset.mem_Icc] at hj
      rw [Finset.mem_Ico]; push_cast; omega)
    (by
      intro hj
      simp only [hJ, Finset.mem_filter, Finset.mem_erase] at hj
      exact hj.1.1 rfl)
    (by
      intro j hj
      simp only [hJ, Finset.mem_filter, Finset.mem_erase, Finset.mem_union, Finset.mem_Icc] at hj
      rw [abs_le]; push_cast; constructor <;> omega)
  have hsum : ((a + 2 * η : ℕ) : ℝ) / ((ℓ : ℝ) - 1) + ((a + S : ℕ) : ℝ) / ((ℓ : ℝ) - 1) =
      ((2 * a + 2 * η + S : ℕ) : ℝ) / ((ℓ : ℝ) - 1) := by
    rw [← add_div]
    congr 1
    push_cast
    ring
  linarith
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
