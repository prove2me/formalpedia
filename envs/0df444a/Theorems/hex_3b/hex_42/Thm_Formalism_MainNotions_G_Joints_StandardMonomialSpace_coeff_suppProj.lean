-- Prove2me | Theorems.hex_3b.hex_42.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_coeff_suppProj
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.coeff_suppProj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:49:45.020426+00:00
-- url     : https://prove2.me/theorems/3b4231b1-5024-5aa1-a1d7-617b03c8f962
-- title:
--   Standard Monomial Space: coeff supp Proj
-- statement:
--   The Standard Monomial Space construction uses the coeff supp Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L413-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L413-L431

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
open Classical

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.coeff_suppProj (R : Type) [CommRing R] {σ : Type} (s : Set (σ →₀ ℕ)) (A : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (suppProj R s A) = if m ∈ s then coeff m A else 0 := by sorry
