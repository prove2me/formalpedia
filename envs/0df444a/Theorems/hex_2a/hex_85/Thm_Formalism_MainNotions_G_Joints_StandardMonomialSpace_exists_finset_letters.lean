-- Prove2me | Theorems.hex_2a.hex_85.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_exists_finset_letters
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.exists_finset_letters
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:32:49.429062+00:00
-- url     : https://prove2.me/theorems/2a8558d9-f6a4-5fde-8df3-c2bb72d3ebeb
-- title:
--   Standard Monomial Space: exists finset letters
-- statement:
--   The Standard Monomial Space construction uses the exists finset letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L358-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L358-L368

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.exists_finset_letters {R : Type} [CommRing R] {ι : Type} {n : ℕ} (F G : MvPolynomial (ι × Fin n) R) :
    ∃ (t : Finset ι) (F' G' : MvPolynomial ({x // x ∈ t} × Fin n) R),
      F = rename (fun v : {x // x ∈ t} × Fin n => ((v.1 : ι), v.2)) F' ∧
      G = rename (fun v : {x // x ∈ t} × Fin n => ((v.1 : ι), v.2)) G' := by sorry
