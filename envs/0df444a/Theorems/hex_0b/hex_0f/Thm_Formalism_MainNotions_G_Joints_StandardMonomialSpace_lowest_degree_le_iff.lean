-- Prove2me | Theorems.hex_0b.hex_0f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lowest_degree_le_iff
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lowest_degree_le_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:07:00.530661+00:00
-- url     : https://prove2.me/theorems/0b0fa0bf-640a-57ae-80ef-eabc6ecf3e44
-- title:
--   Standard Monomial Space: lowest degree le iff
-- statement:
--   The Standard Monomial Space construction uses the lowest degree le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L235-L237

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
variable {R : Type} [CommRing R]

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lowest_degree_le_iff {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι) (G : MvPolynomial (ι × Fin n) R)
    (M : ℤ) : lam1S LL S G ≤ (M : WithBot ℤ) ↔ ∀ k ∈ sDegs LL S (0 : Fin n) G, k ≤ M := by sorry
