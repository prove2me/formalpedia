-- Prove2me | Theorems.hex_21.hex_0c.Thm_P2M_DiscreteGroups_T1_G_enorm_conj__6f2be9092435
-- name    : P2M_DiscreteGroups_T1_G_enorm_conj__6f2be9092435
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:23:05.100804+00:00
-- url     : https://prove2.me/theorems/210c20fe-f4e5-4cc9-b2fe-d8e914882e6b
-- title:
--   P2 M Discrete Groups T1 G enorm conj  6f2be9092435: P2 M Discrete Groups T1 G enorm conj  6f2be9092435
-- statement:
--   The P2 M Discrete Groups T1 G enorm conj  6f2be9092435 construction uses the P2 M Discrete Groups T1 G enorm conj  6f2be9092435 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvA.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvA.lean#L12-L13

import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)

theorem P2M_DiscreteGroups_T1_G_enorm_conj__6f2be9092435 (a : ℂ) : ‖starRingEnd ℂ a‖ₑ = ‖a‖ₑ := by sorry

alias «DiscreteGroups».«T1».«G».«enorm_conj'» := P2M_DiscreteGroups_T1_G_enorm_conj__6f2be9092435
