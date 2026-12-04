-- Prove2me | Theorems.hex_1c.hex_2b.Thm_GlobalTheory_PsCo_Pc1_stOrbCpt
-- name    : GlobalTheory.PsCo.Pc1.stOrbCpt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:06:02.271484+00:00
-- url     : https://prove2.me/theorems/1c2bef45-34ea-599e-8e69-c70738afcd10
-- title:
--   Pc1: st Orb Cpt
-- statement:
--   The Pc1 construction uses the st Orb Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StOrbCpt.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StOrbCpt.lean#L9-L12

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_68.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOrbIntOfIsCompactCentConj
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariant
import Definitions.hex_82.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StOrbCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1

theorem GlobalTheory.PsCo.Pc1.stOrbCpt : GlobalTheory.PsCo.Pc1.StOrbCpt := by sorry
