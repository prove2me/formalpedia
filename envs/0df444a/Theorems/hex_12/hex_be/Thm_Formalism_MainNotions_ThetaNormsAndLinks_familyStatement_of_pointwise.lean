-- Prove2me | Theorems.hex_12.hex_be.Thm_Formalism_MainNotions_ThetaNormsAndLinks_familyStatement_of_pointwise
-- name    : Formalism.MainNotions.ThetaNormsAndLinks.familyStatement_of_pointwise
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:49:46.392322+00:00
-- url     : https://prove2.me/theorems/12be4a99-8047-5b50-bb76-7e1b0229d51b
-- title:
--   Theta Norms And Links: family Statement of pointwise
-- statement:
--   The Theta Norms And Links construction uses the family Statement of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L806-L811
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ThetaNormsAndLinks.lean#L806-L811

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM

theorem Formalism.MainNotions.ThetaNormsAndLinks.familyStatement_of_pointwise {H : WeightAlgebra.KHyp} {C2h A2 CR CRd : ℝ} (hC : 2 ≤ CRd)
    (h : ∀ (D : D7) (L : SizeData₂ D) (nch : NChoice D) (X : LiftErrorLocal.Loc D nch) (Z : Loc8 X) (CT : ℝ),
      Stmt D L X Z H C2h A2 CR CT CRd) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (CH : ℝ) :
    KudlaFamilyStatement H C2h A2 CR CRd Fm CH := by sorry
