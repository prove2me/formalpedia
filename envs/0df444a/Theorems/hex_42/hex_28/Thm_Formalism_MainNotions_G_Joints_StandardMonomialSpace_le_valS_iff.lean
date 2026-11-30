-- Prove2me | Theorems.hex_42.hex_28.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_le_valS_iff
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.le_valS_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:00:55.06173+00:00
-- url     : https://prove2.me/theorems/42289e62-d754-5dbc-a879-44f8bc7afd3e
-- title:
--   Standard Monomial Space: le val S iff
-- statement:
--   The Standard Monomial Space construction uses the le val S iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L231-L233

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.le_valS_iff {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι) (G : MvPolynomial (ι × Fin n) R)
    (th : ℤ) : (th : WithTop ℤ) ≤ valS LL S G ↔ ∀ k ∈ sDegs LL S (lastIdx n) G, th ≤ k := by sorry
