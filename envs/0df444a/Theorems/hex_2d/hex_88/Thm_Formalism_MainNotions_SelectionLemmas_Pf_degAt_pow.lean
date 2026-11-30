-- Prove2me | Theorems.hex_2d.hex_88.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_pow
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.degAt_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:28:45.747334+00:00
-- url     : https://prove2.me/theorems/2d88e0ef-7423-56ed-99b3-e8c6c6f5844e
-- title:
--   Pf: deg At pow
-- statement:
--   The Pf construction uses the deg At pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean#L102-L105

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} {x : ι}

theorem Formalism.MainNotions.SelectionLemmas.Pf.degAt_pow {d : ℕ} {P : MvPolynomial (ι × Fin n) R} (hP : DegAt x d P) (k : ℕ) : DegAt x (k * d) (P ^ k) := by sorry
