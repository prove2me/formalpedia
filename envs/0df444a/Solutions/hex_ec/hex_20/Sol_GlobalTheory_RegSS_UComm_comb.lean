-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:05:30.053284+00:00
-- url     : https://prove2.me/submissions/5795c9c0-2bc1-4c06-93a1-f637952baea9

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution (M : Matrix n n A) (v w : n → A) (hw : w ≠ 0) (l μ μ' c c' : A) (hc : c ≠ c')
    (h1 : M *ᵥ w = l • w) (h2 : M *ᵥ (v + c • w) = μ • (v + c • w))
    (h3 : M *ᵥ (v + c' • w) = μ' • (v + c' • w)) : M *ᵥ v = l • v := by
  rw [mulVec_add, mulVec_smul, h1] at h2 h3
  by_cases hμ : μ = μ'
  · subst hμ
    have h4 : (c - c') • ((l - μ) • w) = 0 := by linear_combination (norm := module) h2 - h3
    rcases smul_eq_zero.1 h4 with h | h
    · exact absurd (sub_eq_zero.1 h) hc
    rcases smul_eq_zero.1 h with h | h
    · have hl : l = μ := sub_eq_zero.1 h
      subst hl
      linear_combination (norm := module) h2
    · exact absurd h hw
  · have h5 : (μ - μ') • v = (c • l - c' • l - μ * c + μ' * c') • w := by
      linear_combination (norm := module) h3 - h2
    have hv : v = ((μ - μ')⁻¹ * (c • l - c' • l - μ * c + μ' * c')) • w := by
      rw [← smul_smul, ← h5, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hμ), one_smul]
    rw [hv, mulVec_smul, h1, smul_comm]
end GlobalTheory.RegSS.UComm
