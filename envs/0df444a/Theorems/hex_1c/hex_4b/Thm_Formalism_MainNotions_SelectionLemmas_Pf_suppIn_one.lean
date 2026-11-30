-- Prove2me | Theorems.hex_1c.hex_4b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_suppIn_one
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.suppIn_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:39.318139+00:00
-- url     : https://prove2.me/theorems/1c4bfab5-7753-50be-aa09-fa55b1a0f320
-- title:
--   Pf: supp In one
-- statement:
--   The Pf construction uses the supp In one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L28-L30

import Definitions.hex_c5.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ColumnWordReductionOfFour
import Definitions.hex_9e.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ValuationLambdaFieldProperties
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
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.suppIn_one (s : Set ℤ) (h0 : (0 : ℤ) ∈ s) (a : GLCoord R n) : SuppIn s (LaurentPolynomial.C a) := by sorry
