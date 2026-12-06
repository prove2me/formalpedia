-- Prove2me | Theorems.hex_35.hex_1d.Thm_GlobalTheory_LKCountComm_relIndex_triple_inf_ne_zero_of_relIndex_ne_zero
-- name    : GlobalTheory.LKCountComm.relIndex_triple_inf_ne_zero_of_relIndex_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:38:24.736505+00:00
-- url     : https://prove2.me/theorems/351d41e8-f436-5e81-9344-1096d5afc289
-- title:
--   LKCount Comm: rel Index triple inf ne zero of rel Index ne zero
-- statement:
--   The LKCount Comm construction uses the rel Index triple inf ne zero of rel Index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPointCountOneClassCommensurable.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPointCountOneClassCommensurable.lean#L16-L19

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCountComm
variable {G : Type} [Group G]

theorem GlobalTheory.LKCountComm.relIndex_triple_inf_ne_zero_of_relIndex_ne_zero {U V W : Subgroup G} (hV : V.relIndex U ≠ 0) (hW : W.relIndex U ≠ 0) :
    (U ⊓ V ⊓ W).relIndex U ≠ 0 := by sorry
