-- Prove2me | Theorems.hex_27.hex_57.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lowest_degree_compose_le
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lowest_degree_compose_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:02.961927+00:00
-- url     : https://prove2.me/theorems/2757dfeb-5257-5f0e-a21d-53bcdbc9d150
-- title:
--   Standard Monomial Space: lowest degree compose le
-- statement:
--   The Standard Monomial Space construction uses the lowest degree compose le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L653-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L653-L656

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lowest_degree_compose_le {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R) : lam1S LL S (polComp R n d A) ≤ lam1S LL S A := by sorry
