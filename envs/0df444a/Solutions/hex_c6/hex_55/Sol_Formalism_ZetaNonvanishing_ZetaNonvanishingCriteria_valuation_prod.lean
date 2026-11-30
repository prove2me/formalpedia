-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.valuation_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:28:16.952917+00:00
-- url     : https://prove2.me/submissions/f5ec33bd-1bf2-4e5b-8670-56944f7f5bee

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal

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
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] (s : Finset ℤ) (f : ℤ → ℤ_[ℓ])
    (hf : ∀ j ∈ s, f j ≠ 0) :
    (∏ j ∈ s, f j) ≠ 0 ∧ PadicInt.valuation (∏ j ∈ s, f j) = ∑ j ∈ s, (f j).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨mul_ne_zero hfa h1, by rw [PadicInt.valuation_mul hfa h1, h2]⟩
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
