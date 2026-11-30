-- Prove2me | Theorems.hex_43.hex_90.Thm_DiscreteGroups_T1_G_tst_norm
-- name    : DiscreteGroups.T1.G.tst_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:59:38.233277+00:00
-- url     : https://prove2.me/theorems/4390032c-edb7-50cf-8183-b0c73eca268a
-- title:
--   G: tst norm
-- statement:
--   The G construction uses the tst norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvA.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvA.lean#L15-L17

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

theorem DiscreteGroups.T1.G.tst_norm {φ : X.G → ℂ} (hφ : Tst φ) : Tst (fun w => ((‖φ w‖ : ℝ) : ℂ)) := by sorry
