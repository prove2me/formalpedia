-- Prove2me | Theorems.hex_0b.hex_33.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_polComp_of_ne
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:06.668554+00:00
-- url     : https://prove2.me/theorems/0b335f7f-d173-51ec-aa69-d46c806e0aed
-- title:
--   Standard Monomial Space: pol Comp of ne
-- statement:
--   The Standard Monomial Space construction uses the pol Comp of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L496-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L496-L503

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_of_ne (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d d' : ι → ℕ) (A : MvPolynomial (ι × Fin n) R)
    (hA : A ∈ Pol R n d') (hd : d ≠ d') : polComp R n d A = 0 := by sorry
