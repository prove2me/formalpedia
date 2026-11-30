-- Prove2me | Theorems.hex_38.hex_8a.Thm_GlobalTheory_MeetsGen_map_uElt
-- name    : GlobalTheory.MeetsGen.map_uElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:05.727812+00:00
-- url     : https://prove2.me/theorems/388ab34a-d1d2-5e15-8edf-8ff66cd69331
-- title:
--   Meets Gen: map u Elt
-- statement:
--   The Meets Gen construction uses the map u Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UupEqOneOfLeOne.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UupEqOneOfLeOne.lean#L28-L32

import Mathlib
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MeetsGen

theorem GlobalTheory.MeetsGen.map_uElt {E L G : Type} [Field E] [Field L] [Group G] [Fintype G] (j : E →+* L) (U : Subgroup G) [Fintype U]
    (f : U → E) (e : MonoidAlgebra E G) :
    MonoidAlgebra.mapRingHom G j (uElt U f e) = uElt U (fun u => j (f u)) (MonoidAlgebra.mapRingHom G j e) := by sorry
