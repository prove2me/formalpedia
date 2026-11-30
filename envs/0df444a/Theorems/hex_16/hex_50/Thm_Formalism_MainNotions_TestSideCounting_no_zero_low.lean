-- Prove2me | Theorems.hex_16.hex_50.Thm_Formalism_MainNotions_TestSideCounting_no_zero_low
-- name    : Formalism.MainNotions.TestSideCounting.no_zero_low
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:39.367944+00:00
-- url     : https://prove2.me/theorems/1650868f-b3e5-53c4-b4ce-172c6eaf6299
-- title:
--   Test Side Counting: no zero low
-- statement:
--   The Test Side Counting construction uses the no zero low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L131-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/DgFalseDiag.lean#L131-L153

import Definitions.hex_93.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_IsMultiHom
import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Theorems.hex_c0.hex_df.Thm_Formalism_L2_G_Model_Nv_false_eq
import Theorems.hex_ed.hex_e4.Thm_Formalism_L2_G_Model_Nv_true_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv Nv_true_eq Nv_false_eq)
open scoped MonomialOrder

theorem Formalism.MainNotions.TestSideCounting.no_zero_low {k : ℕ} (x : Fin k × Fin k →₀ ℕ) (hI : Interlaced x) (h0 : ∀ (z : Fin k), z.val = 0 → ∀ t, x (z, t) = 0) :
    ∀ (n : ℕ) (t a : Fin k), t.val = n → a.val ≤ n → x (a, t) = 0 := by sorry
