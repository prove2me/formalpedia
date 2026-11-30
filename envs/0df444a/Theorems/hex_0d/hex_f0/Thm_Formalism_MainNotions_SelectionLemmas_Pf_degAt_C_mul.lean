-- Prove2me | Theorems.hex_0d.hex_f0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_C_mul
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.degAt_C_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:26.37747+00:00
-- url     : https://prove2.me/theorems/0df0cfc3-69ed-521e-8417-4f04f386629c
-- title:
--   Pf: deg At C mul
-- statement:
--   The Pf construction uses the deg At C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentProductDegreeDetermined.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentProductDegreeDetermined.lean#L123-L129

import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
import Definitions.hex_ef.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentProductDegreeDetermined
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.degAt_C_mul {R : Type} [CommRing R] {ι : Type} {n : ℕ} {x : ι} {d : ℕ} (c : R)
    {P : MvPolynomial (ι × Fin n) R} (h : DegAt x d P) : DegAt x d (C c * P) := by sorry
