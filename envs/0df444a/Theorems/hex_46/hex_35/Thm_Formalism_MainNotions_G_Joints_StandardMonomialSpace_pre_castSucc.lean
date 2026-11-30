-- Prove2me | Theorems.hex_46.hex_35.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pre_castSucc
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.pre_castSucc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:43:13.338025+00:00
-- url     : https://prove2.me/theorems/46351150-de7d-5d1f-af69-d74f54f9abe0
-- title:
--   Standard Monomial Space: pre cast Succ
-- statement:
--   The Standard Monomial Space construction uses the pre cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L714-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L714-L716

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.pre_castSucc {N : ℕ} (i : Fin N) : pre i.castSucc = {k : Fin N | k < i} := by sorry
