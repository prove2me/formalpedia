-- Prove2me | Theorems.hex_00.hex_ca.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_C_mul_T
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.SuppIn.C_mul_T
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:00:16.848405+00:00
-- url     : https://prove2.me/theorems/00ca393b-d3dd-5597-8f42-838c45f87861
-- title:
--   Supp In: C mul T
-- statement:
--   The Supp In construction uses the C mul T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L181-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L181-L186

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.SuppIn.C_mul_T {n : ℕ} {s : Set ℤ} (a : GLCoord R n) (k : ℤ) (hk : k ∈ s) :
    SuppIn s (LaurentPolynomial.C a * LaurentPolynomial.T k) := by sorry
