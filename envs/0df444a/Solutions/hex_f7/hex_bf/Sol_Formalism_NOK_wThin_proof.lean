-- Prove2me | solution 1 for Formalism.NOK.wThin_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:57:12.239902+00:00
-- url     : https://prove2.me/submissions/14f60f36-fab2-4f76-819c-180b1897b1bd

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Theorems.hex_e2.hex_d3.Thm_Formalism_NOK_wStep_mono
import Theorems.hex_c7.hex_d0.Thm_Formalism_NOK_wStep_contract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : WThin := by
  intro ℓ lam G X₀ j x H hℓ hlam hG hX₀ hx0 hH hstep
  have hd : 0 < ℓ - 1 := by linarith
  set t := (2 * G + lam) / (ℓ - 1) with ht
  have htH : 2 * G + lam = (ℓ - 1) * t := by rw [ht]; field_simp
  have claim : ∀ k, k ≤ j → x k ≤ X₀ / (ℓ - 1) ^ k + t + 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : 0 ≤ t := div_nonneg (by linarith) hd.le
      simp only [pow_zero, div_one]
      linarith
    | succ k ih =>
      intro hk
      have hk' : k < j := by omega
      have hprev := ih hk'.le
      set z := X₀ / (ℓ - 1) ^ (k + 1) with hzdef
      have hz : 0 ≤ z := div_nonneg hX₀ (pow_nonneg hd.le _)
      have hzk : X₀ / (ℓ - 1) ^ k = (ℓ - 1) * z := by
        rw [hzdef, pow_succ]; field_simp
      rw [hzk] at hprev
      calc x (k + 1) ≤ WStep ℓ (H k) lam (x k) := hstep k hk'
        _ ≤ WStep ℓ (2 * G) lam ((ℓ - 1) * z + t + 2) := wStep_mono hℓ (hH k hk') hprev
        _ ≤ z + t + 2 := wStep_contract hℓ hlam hz htH
  have := claim j le_rfl
  linarith
end Formalism.NOK
