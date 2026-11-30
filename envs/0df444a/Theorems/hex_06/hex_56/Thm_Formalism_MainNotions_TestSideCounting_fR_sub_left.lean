-- Prove2me | Theorems.hex_06.hex_56.Thm_Formalism_MainNotions_TestSideCounting_fR_sub_left
-- name    : Formalism.MainNotions.TestSideCounting.fR_sub_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:18:07.825815+00:00
-- url     : https://prove2.me/theorems/065647c6-3f14-5c49-ad29-17efe3d4892f
-- title:
--   Test Side Counting: f R sub left
-- statement:
--   The Test Side Counting construction uses the f R sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FRSmulRight.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FRSmulRight.lean#L29-L30

import Definitions.hex_67.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_MemHdIff
import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
variable {τ K : Type} [CommRing K]

theorem Formalism.MainNotions.TestSideCounting.fR_sub_left (f f' g : MvPolynomial τ K) : fockR (f - f') g = fockR f g - fockR f' g := by sorry
