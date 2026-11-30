-- Prove2me | Theorems.hex_32.hex_a7.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_graded
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_graded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:00.188062+00:00
-- url     : https://prove2.me/theorems/32a71946-fb58-5136-af00-c79501b77edb
-- title:
--   Standard Monomial Space: li graded
-- statement:
--   The Standard Monomial Space construction uses the li graded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1271-L1294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1271-L1294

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_graded {R : Type} [CommRing R] {σ ι κ : Type} (f : ι → MvPolynomial σ R) (d : ι → κ)
    (T : κ → Set (σ →₀ ℕ)) (hT : ∀ k k' m, m ∈ T k → m ∈ T k' → k = k')
    (hmem : ∀ x, f x ∈ restrictSupport R (T (d x)))
    (hli : ∀ k, LinearIndependent R (fun x : {x // d x = k} => f x)) : LinearIndependent R f := by sorry
