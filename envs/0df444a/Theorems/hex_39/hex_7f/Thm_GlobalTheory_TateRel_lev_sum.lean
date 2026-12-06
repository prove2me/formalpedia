-- Prove2me | Theorems.hex_39.hex_7f.Thm_GlobalTheory_TateRel_lev_sum
-- name    : GlobalTheory.TateRel.lev_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:10:44.516848+00:00
-- url     : https://prove2.me/theorems/397f7837-a038-5508-93dc-e80bd9733171
-- title:
--   Tate Rel: lev sum
-- statement:
--   The Tate Rel construction uses the lev sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEndomorphismPowLevelComponentEqOneOfRelation.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdEndomorphismPowLevelComponentEqOneOfRelation.lean#L7-L12

import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_85.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdEndomorphismPowLevelComponentEqOneOfRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTLat
open GlobalTheory GlobalTheory.TateRel

theorem GlobalTheory.TateRel.lev_sum {M : Type} [CommGroup M] {l : ℕ} {ι : Type} (s : Finset ι) (f : ι → Tate l M) (N : ℕ) :
    (∑ i ∈ s, f i).lev N = ∏ i ∈ s, (f i).lev N := by sorry
