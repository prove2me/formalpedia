-- Prove2me | Theorems.hex_30.hex_f3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_detX_ne_zero
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.detX_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:32:45.838217+00:00
-- url     : https://prove2.me/theorems/30f3eb5f-e15d-5ff6-afcc-93bc2c254c25
-- title:
--   Standard Monomial Space: det X ne zero
-- statement:
--   The Standard Monomial Space construction uses the det X ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L299-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L299-L312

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.detX_ne_zero [Nontrivial R] {ι : Type} {n : ℕ} (y : Fin n → ι) (hy : Function.Injective y) :
    Matrix.det (Matrix.of fun a b : Fin n => (X (y a, b) : MvPolynomial (ι × Fin n) R)) ≠ 0 := by sorry
