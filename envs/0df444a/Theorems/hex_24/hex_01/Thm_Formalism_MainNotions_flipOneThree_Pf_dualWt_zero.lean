-- Prove2me | Theorems.hex_24.hex_01.Thm_Formalism_MainNotions_flipOneThree_Pf_dualWt_zero
-- name    : Formalism.MainNotions.flipOneThree.Pf.dualWt_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:19.707301+00:00
-- url     : https://prove2.me/theorems/24017a59-6561-5ec0-b910-a95a1ccc3a2d
-- title:
--   Pf: dual Wt zero
-- statement:
--   The Pf construction uses the dual Wt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LastNeZero.lean#L44-L46

import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.dualWt_zero (m : ℕ) : dualWt (0 : Fin (m + 1) → ℤ) = 0 := by sorry
