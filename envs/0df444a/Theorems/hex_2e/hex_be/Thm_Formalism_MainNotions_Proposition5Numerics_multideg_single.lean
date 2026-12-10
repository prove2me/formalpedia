-- Prove2me | Theorems.hex_2e.hex_be.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_single
-- name    : Formalism.MainNotions.Proposition5Numerics.multideg_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:42:54.495805+00:00
-- url     : https://prove2.me/theorems/2ebe8115-edaf-5b1c-90d0-2f66ee037a68
-- title:
--   Proposition5 Numerics: multideg single
-- statement:
--   The Proposition5 Numerics construction uses the multideg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L23-L30

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_c7.hex_9a.Thm_Formalism_MainNotions_G_Joints_multideg_single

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
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.multideg_single (v : ι × Fin n) (b : ℕ) (i : ι) :
    multideg (Finsupp.single v b) i = if v.1 = i then b else 0 := by sorry
