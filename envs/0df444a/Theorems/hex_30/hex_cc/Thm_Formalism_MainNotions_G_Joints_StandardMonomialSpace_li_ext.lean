-- Prove2me | Theorems.hex_30.hex_cc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_ext
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:58.533654+00:00
-- url     : https://prove2.me/theorems/30cc1add-a3ee-5d5a-90a9-24896d3705b9
-- title:
--   Standard Monomial Space: li ext
-- statement:
--   The Standard Monomial Space construction uses the li ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1362-L1403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1362-L1403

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_ext {R : Type} [CommRing R] {σ τ α β : Type} (u : α → MvPolynomial σ R) (v : β → MvPolynomial τ R)
    (hu : LinearIndependent R u) (hv : LinearIndependent R v) :
    LinearIndependent R
      (fun x : α × β => (rename Sum.inl (u x.1) * rename Sum.inr (v x.2) : MvPolynomial (σ ⊕ τ) R)) := by sorry
