-- Prove2me | Theorems.hex_32.hex_d3.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_X_mem
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_twistSub_X_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:48:37.224103+00:00
-- url     : https://prove2.me/theorems/32d38cc2-2269-4c39-aad5-f4f741ccb7bb
-- title:
--   Standard Monomial Space: hom twist Sub X mem
-- statement:
--   The Standard Monomial Space construction uses the hom twist Sub X mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L562-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L562-L570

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
open Classical

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_twistSub_X_mem {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (v : ι × Fin n) : twistSub LL S j (X v : MvPolynomial (ι × Fin n) R) ∈
      Pol (GLLaurent R n) n (fun i => if i = v.1 then 1 else 0) := by sorry
