-- Prove2me | Theorems.hex_05.hex_d7.Thm_Formalism_MainNotions_LeviCoordinates_cover_radius_of_admitted
-- name    : Formalism.MainNotions.LeviCoordinates.cover_radius_of_admitted
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:26.328146+00:00
-- url     : https://prove2.me/theorems/05d7cd47-322b-5277-9934-441482739a5f
-- title:
--   Levi Coordinates: cover radius of admitted
-- statement:
--   The Levi Coordinates construction uses the cover radius of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean#L120-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean#L120-L155

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_c3.hex_cd.Def_Formalism_FlagUnipotentLattices_CoveringRadius2
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData

theorem Formalism.MainNotions.LeviCoordinates.cover_radius_of_admitted (D : Formalism.BasicNotions.D7) (h : adm5 D) : Formalism.HermitianLatticeCounting.S7.CoveringRadius2 := by sorry
