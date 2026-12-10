-- Prove2me | Theorems.hex_19.hex_df.Thm_Formalism_MainNotions_Proposition5Numerics_offT_eq_self
-- name    : Formalism.MainNotions.Proposition5Numerics.offT_eq_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:51:14.986269+00:00
-- url     : https://prove2.me/theorems/19dffa30-4a84-5838-a01c-349b6779b45a
-- title:
--   Proposition5 Numerics: off T eq self
-- statement:
--   The Proposition5 Numerics construction uses the off T eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L34-L35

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

theorem Formalism.MainNotions.Proposition5Numerics.offT_eq_self (M : ι × Fin n →₀ ℕ) (h : ∀ v ∈ M.support, v.1 ∉ T) : offT T M = M := by sorry
