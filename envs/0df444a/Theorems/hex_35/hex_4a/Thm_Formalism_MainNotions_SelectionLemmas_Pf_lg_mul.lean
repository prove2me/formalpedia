-- Prove2me | Theorems.hex_35.hex_4a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lg_mul
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:48:33.449188+00:00
-- url     : https://prove2.me/theorems/354a78c1-bff9-57c9-92e7-632c7d0730a2
-- title:
--   Pf: lg mul
-- statement:
--   The Pf construction uses the lg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ValuationLambdaFieldProperties.lean#L67-L69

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
variable (D : Formalism.BasicNotions.D7) (hV : Formalism.MainNotions.CovariantDegrees.ValuationsAdditive D) {R : Type} [Field R] {n : ℕ} [NeZero n] (S : Set ℤ)
include hV

theorem Formalism.MainNotions.SelectionLemmas.Pf.lg_mul {a b : ℤ} {P Q : MvPolynomial (ℤ × Fin n) R} (hP : lam1S LZ S P ≤ (a : WithBot ℤ))
    (hQ : lam1S LZ S Q ≤ (b : WithBot ℤ)) : lam1S LZ S (P * Q) ≤ ((a + b : ℤ) : WithBot ℤ) := by sorry
