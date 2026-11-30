-- Prove2me | Theorems.hex_0a.hex_8f.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_gL_mul_gLinv
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.gL_mul_gLinv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:42:49.711998+00:00
-- url     : https://prove2.me/theorems/0a8f3805-9b5b-510e-acf9-ac3eff4a98dd
-- title:
--   Standard Monomial Space: g L mul g Linv
-- statement:
--   The Standard Monomial Space construction uses the g L mul g Linv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L254-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L254-L269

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.gL_mul_gLinv (n : ℕ) : gL R n * gLinv R n = 1 := by sorry
