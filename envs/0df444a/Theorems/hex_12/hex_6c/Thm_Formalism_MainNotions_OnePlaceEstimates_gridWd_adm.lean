-- Prove2me | Theorems.hex_12.hex_6c.Thm_Formalism_MainNotions_OnePlaceEstimates_gridWd_adm
-- name    : Formalism.MainNotions.OnePlaceEstimates.gridWd_adm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:06:09.440473+00:00
-- url     : https://prove2.me/theorems/126c227c-aef9-59b5-8705-a9ca5dd1d09b
-- title:
--   One Place Estimates: grid Wd adm
-- statement:
--   The One Place Estimates construction uses the grid Wd adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OnePlaceEstimates.lean#L539-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OnePlaceEstimates.lean#L539-L566

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Filter Topology NumberField
open scoped ContDiff ComplexOrder nonZeroDivisors
open Formalism Formalism.MainNotions Formalism.MainNotions.OnePlaceEstimates
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA

theorem Formalism.MainNotions.OnePlaceEstimates.gridWd_adm {r : ℕ} {y0 a b : ℝ} {w : Word} (h : GridWd r y0 w) (ha : a ≤ y0)
    (hb : y0 + 30 * ((r : ℝ) + 1) ^ 2 - 4 ≤ b) : Admissible (Set.Icc a b) w := by sorry
