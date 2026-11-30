-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.expC_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:39.49604+00:00
-- url     : https://prove2.me/submissions/f5b9ecb5-d825-4b49-80f7-d16dce208438

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open Formalism.BasicNotions Formalism.MainNotions Finset
variable (D : D7) (L : SizeData₂ D)
namespace GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
theorem _root_.solution : bigR D ^ 8 * degStar D L ^ 2 ≤ (3 : ℝ) ^ expC D L ∧ max 4 (2 * expQ D L) ≤ expC D L := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (bigR D ^ 8 * degStar D L ^ 2) (by norm_num : (1 : ℝ) < 3)
  have : n + max 4 (2 * expQ D L) ∈
      {c : ℕ | bigR D ^ 8 * degStar D L ^ 2 ≤ (3 : ℝ) ^ c ∧ max 4 (2 * expQ D L) ≤ c} :=
    ⟨hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), by omega⟩
  exact Nat.sInf_mem ⟨_, this⟩
end GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
