-- Prove2me | Theorems.hex_19.hex_ce.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_pow_ne_one
-- name    : Formalism.MainNotions.N.Ln03.Pf.ValuationPow.pow_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:20.118976+00:00
-- url     : https://prove2.me/theorems/19ce1937-df04-40c2-a169-d20fba64805f
-- title:
--   Valuation Pow: pow ne one
-- statement:
--   The Valuation Pow construction uses the pow ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L239-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/VSumPowNonneg.lean#L239-L261

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.Ln03.Pf.ValuationPow.pow_ne_one (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hvp : v (p : LL) = 1) (u : LL)
    (hu : v (u - 1) = 1) (k : ℕ) (hk : 0 < k) : u ^ k ≠ 1 := by sorry
