-- Prove2me | Theorems.hex_3f.hex_11.Thm_GlobalTheory_PowerEqOneClose_eq_one_of_pow_eq_one
-- name    : GlobalTheory.PowerEqOneClose.eq_one_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:23.840801+00:00
-- url     : https://prove2.me/theorems/3f11d2f4-6201-4e20-b05e-eea416eabf66
-- title:
--   Power Eq One Close: eq one of pow eq one
-- statement:
--   The Power Eq One Close construction uses the eq one of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfPowEqOne.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqOneOfPowEqOne.lean#L30-L43

import Mathlib
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
open GlobalTheory GlobalTheory.PowerEqOneClose

theorem GlobalTheory.PowerEqOneClose.eq_one_of_pow_eq_one {K : Type u_1} [NormedField K] [IsUltrametricDist K] (m : ℕ)
    (hm : ‖(m : K)‖ = (1 : ℝ)) (u : K) (hu : u ^ m = (1 : K)) (h : ‖u - (1 : K)‖ < (1 : ℝ)) :
    u = (1 : K) := by sorry
