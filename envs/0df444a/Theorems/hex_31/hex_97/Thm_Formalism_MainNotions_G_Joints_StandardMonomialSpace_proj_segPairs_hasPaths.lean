-- Prove2me | Theorems.hex_31.hex_97.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_segPairs_hasPaths
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_segPairs_hasPaths
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:43:01.396571+00:00
-- url     : https://prove2.me/theorems/319735ec-5bd6-5881-831d-ec851adc1e11
-- title:
--   Standard Monomial Space: proj seg Pairs has Paths
-- statement:
--   The Standard Monomial Space construction uses the proj seg Pairs has Paths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2396-L2399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2396-L2399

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_segPairs_hasPaths [NeZero r] {K : ℕ} [NeZero K] (m : ℤ → ℤ) (th o : ℤ → ℝ) :
    ∀ q ∈ segPairs F j K m th o, proj_HasPaths (segLL F j) q := by sorry
