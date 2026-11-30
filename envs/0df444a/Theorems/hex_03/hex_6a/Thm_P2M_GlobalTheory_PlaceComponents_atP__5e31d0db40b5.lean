-- Prove2me | Theorems.hex_03.hex_6a.Thm_P2M_GlobalTheory_PlaceComponents_atP__5e31d0db40b5
-- name    : P2M_GlobalTheory_PlaceComponents_atP__5e31d0db40b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:38:57.095056+00:00
-- url     : https://prove2.me/theorems/036a7210-3500-510b-818c-c67578e73e6d
-- title:
--   P2 M Global Theory Place Components at P  5e31d0db40b5: P2 M Global Theory Place Components at P  5e31d0db40b5
-- statement:
--   The P2 M Global Theory Place Components at P  5e31d0db40b5 construction uses the P2 M Global Theory Place Components at P  5e31d0db40b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceNorm.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceNorm.lean#L24-L24

import Mathlib
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceComponents
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem P2M_GlobalTheory_PlaceComponents_atP__5e31d0db40b5 (c : D.host.K) : atP D lam c = homP D lam c := by sorry

alias «GlobalTheory».«PlaceComponents».«atP₂» := P2M_GlobalTheory_PlaceComponents_atP__5e31d0db40b5
