-- Prove2me | Theorems.hex_3e.hex_e0.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistSub_polComp
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistSub_polComp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:46:33.865799+00:00
-- url     : https://prove2.me/theorems/3ee0aac2-87a4-5cd9-bb11-f5bb4446ffe1
-- title:
--   Standard Monomial Space: twist Sub pol Comp
-- statement:
--   The Standard Monomial Space construction uses the twist Sub pol Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L616-L629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L616-L629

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.twistSub_polComp {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R) :
    twistSub LL S j (polComp R n d A) = polComp (GLLaurent R n) n d (twistSub LL S j A) := by sorry
