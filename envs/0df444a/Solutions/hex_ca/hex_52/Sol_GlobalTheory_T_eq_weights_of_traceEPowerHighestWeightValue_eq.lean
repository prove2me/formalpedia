-- Prove2me | solution 1 for GlobalTheory.T.eq_weights_of_traceEPowerHighestWeightValue_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:28:29.298354+00:00
-- url     : https://prove2.me/submissions/9bc00af9-7175-4e3f-8ec9-31ba95c595e0

import Mathlib
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEq
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEqStatement
import Theorems.hex_de.hex_cc.Thm_GlobalTheory_Alc_eq_of_hcVal_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] (N : ℕ) (ν μ : Fin N → ℕ), Antitone ν → Antitone μ → (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ μ ⟨0, h⟩ ≤ ν ⟨0, h⟩ ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) → (∀ j, hcVal k (fun i => (μ i : k)) j = hcVal k (fun i => (ν i : k)) j) → μ = ν := by
  first | exact @GlobalTheory.Alc.eq_of_hcVal_eq | exact GlobalTheory.Alc.eq_of_hcVal_eq | (intros; apply GlobalTheory.Alc.eq_of_hcVal_eq <;> assumption)
end _root_.GlobalTheory.T
