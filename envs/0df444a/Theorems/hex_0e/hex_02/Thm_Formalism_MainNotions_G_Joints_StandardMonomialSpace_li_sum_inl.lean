-- Prove2me | Theorems.hex_0e.hex_02.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_sum_inl
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_sum_inl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:43:00.133945+00:00
-- url     : https://prove2.me/theorems/0e022acd-cae2-571f-a526-39591a1ee0d6
-- title:
--   Standard Monomial Space: li sum inl
-- statement:
--   The Standard Monomial Space construction uses the li sum inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1344-L1349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1344-L1349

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_sum_inl {R σ τ : Type} [CommRing R] (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = MvPolynomial.map C p := by sorry
