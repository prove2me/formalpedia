-- Prove2me | Theorems.hex_20.hex_de.Thm_Formalism_MainNotions_LeviCoordinates_qt_cover
-- name    : Formalism.MainNotions.LeviCoordinates.qt_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:00.828661+00:00
-- url     : https://prove2.me/theorems/20def590-c8ec-4409-ab51-98918f058e5a
-- title:
--   Levi Coordinates: qt cover
-- statement:
--   The Levi Coordinates construction uses the qt cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean#L91-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/DedekindResidueLeOfAdmitted.lean#L91-L116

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
variable {N : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin N))) [DiscreteTopology L] [IsZLattice ℝ L]

theorem Formalism.MainNotions.LeviCoordinates.qt_cover (h5 : covRad (L : Set (EuclideanSpace ℝ (Fin N))) * firstMin (dualLat L) ≤ (N : ℝ) / 2)
    (κ : ℝ) (hκ : 0 < κ) (hd : ∀ y ∈ dualLat L, y ≠ 0 → κ ≤ ‖y‖) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ y ∈ L, ‖x - y‖ ≤ (N : ℝ) / (2 * κ) := by sorry
