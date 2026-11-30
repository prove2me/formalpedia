-- Prove2me | Theorems.hex_38.hex_b9.Thm_GlobalTheory_ZalgCpt_zalg_comm_cptRep
-- name    : GlobalTheory.ZalgCpt.zalg_comm_cptRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:26:11.570637+00:00
-- url     : https://prove2.me/theorems/38b90f22-c316-5fa9-8aa6-79fc59a48a82
-- title:
--   Zalg Cpt: zalg comm cpt Rep
-- statement:
--   The Zalg Cpt construction uses the zalg comm cpt Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemZalgCommuteCompactRep.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemZalgCommuteCompactRep.lean#L9-L19

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.ZalgCpt

theorem GlobalTheory.ZalgCpt.zalg_comm_cptRep : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (k : GlobalTheory.CuspRep.Kinf E a) (z : Module.End ℂ (GlobalTheory.CuspRep.Sm E a)),
    z ∈ GlobalTheory.CuspRep.Zalg E a → z * GlobalTheory.CuspRep.cptRep E a k = GlobalTheory.CuspRep.cptRep E a k * z := by sorry
