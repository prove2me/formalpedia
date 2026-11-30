-- Prove2me | Theorems.hex_1b.hex_3f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segVar_injective
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.segVar_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:14:03.389687+00:00
-- url     : https://prove2.me/theorems/1b3f989a-95cb-4ad5-b053-6b7a1c9123d8
-- title:
--   Standard Monomial Space: seg Var injective
-- statement:
--   The Standard Monomial Space construction uses the seg Var injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L694-L697
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L694-L697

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.segVar_injective (n : ℕ) : Function.Injective (fun v : Fin (segN F j) × Fin n => (segE F j v.1, v.2)) := by sorry
