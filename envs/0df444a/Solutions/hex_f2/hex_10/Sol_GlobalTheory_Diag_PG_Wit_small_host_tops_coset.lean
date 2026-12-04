-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.small_host_tops_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:05:18.324475+00:00
-- url     : https://prove2.me/submissions/b2070989-95a1-475c-8132-440c183023e5

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_0b.hex_2c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_h_injective_ac6f7ae456b6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution : TopsCoset H1 1 where
  lo := by decide
  hi := by decide
  coset := ⟨0, fun t => Finset.mem_image.trans
    ⟨fun ⟨s, _, h⟩ => ⟨s, congrArg R0.h h.symm⟩, fun ⟨s, h⟩ => ⟨s, Finset.mem_univ _, (exampleRanks_h_injective h).symm⟩⟩⟩
end GlobalTheory.Diag.PG.Wit
