-- Prove2me | Theorems.hex_29.hex_e3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segRen_mul
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.segRen_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:53:06.493557+00:00
-- url     : https://prove2.me/theorems/29e35b7b-5d3d-4762-8036-f15871845fa3
-- title:
--   Standard Monomial Space: seg Ren mul
-- statement:
--   The Standard Monomial Space construction uses the seg Ren mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L737-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L737-L742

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.segRen_mul {R : Type} [CommRing R] {K : ℕ} (a : MvPolynomial (Fin (segN F j) × Fin r) R)
    (g : MvPolynomial (Fin (segN F j) × Fin K) R) :
    segRen F j R (r + K) (rename (plVar (K := K)) a * rename (tanVar (r := r)) g) =
      plEmb R r K (segRen F j R r a) * nmEmb R r K (segRen F j R K g) := by sorry
