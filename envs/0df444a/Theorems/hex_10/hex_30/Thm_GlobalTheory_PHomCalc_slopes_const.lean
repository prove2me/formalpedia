-- Prove2me | Theorems.hex_10.hex_30.Thm_GlobalTheory_PHomCalc_slopes_const
-- name    : GlobalTheory.PHomCalc.slopes_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:32.177726+00:00
-- url     : https://prove2.me/theorems/10302a64-4eea-58c6-8fd6-a76a9a83baea
-- title:
--   PHom Calc: slopes const
-- statement:
--   The PHom Calc construction uses the slopes const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L118-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L118-L203

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc

theorem GlobalTheory.PHomCalc.slopes_const {p h s m : ℕ} (hp : 2 ≤ p) (hs : s < h) (hm : 1 ≤ m) (a b : ℝ → ℤ)
    (ha : ∀ r t : ℝ, 0 < r → r < t → t < 1 → a t ≤ a r)
    (hb : ∀ r t : ℝ, 0 < r → r < t → t < 1 → b t ≤ b r)
    (hbq : ∀ r : ℝ, 0 < r → r < 1 → b (r / (p:ℝ) ^ h) = b r + s)
    (hg : ∀ r : ℝ, 0 < r → r < 1 / (p:ℝ) → a (p * r) - m * b (p * r) = a r - m * b r) :
    ∀ r t : ℝ, 0 < r → r < 1 → 0 < t → t < 1 → a t - m * b t = a r - m * b r := by sorry
