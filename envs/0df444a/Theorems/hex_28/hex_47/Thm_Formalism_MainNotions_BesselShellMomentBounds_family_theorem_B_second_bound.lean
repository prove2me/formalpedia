-- Prove2me | Theorems.hex_28.hex_47.Thm_Formalism_MainNotions_BesselShellMomentBounds_family_theorem_B_second_bound
-- name    : Formalism.MainNotions.BesselShellMomentBounds.family_theorem_B_second_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:47:06.305137+00:00
-- url     : https://prove2.me/theorems/284739c3-7599-53dd-bdcc-be7189ff2e63
-- title:
--   Bessel Shell Moment Bounds: family theorem B second bound
-- statement:
--   The Bessel Shell Moment Bounds construction uses the family theorem B second bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L306-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BesselShellMomentBounds.lean#L306-L308

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames

theorem Formalism.MainNotions.BesselShellMomentBounds.family_theorem_B_second_bound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Formalism.MainNotions.OnePlaceEstimates.FamilyTheoremBSecondBound Fm 64 := by sorry
