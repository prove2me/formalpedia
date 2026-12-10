-- Prove2me | Theorems.hex_37.hex_85.Thm_Formalism_MainNotions_Proposition5Numerics_onT_add_offT
-- name    : Formalism.MainNotions.Proposition5Numerics.onT_add_offT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T01:05:26.977973+00:00
-- url     : https://prove2.me/theorems/3785fc78-68f6-5df3-a315-ac01c286c0df
-- title:
--   Proposition5 Numerics: on T add off T
-- statement:
--   The Proposition5 Numerics construction uses the on T add off T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L19-L20

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {ι : Type*} {n : ℕ} (T : Set ι)

theorem Formalism.MainNotions.Proposition5Numerics.onT_add_offT (mo : ι × Fin n →₀ ℕ) : onT T mo + offT T mo = mo := by sorry
