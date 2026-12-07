-- Prove2me | solution 2 for CompanionTheory.RgGu.NR.Sig.mk_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:38.418759+00:00
-- url     : https://prove2.me/submissions/8f8a898a-94b0-4258-a614-b85cef2786f4

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_2a.hex_3f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_PosMkIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
theorem solution (M : Fin (finrank ℂ W) → Fin (finrank ℂ W) → ℂ) (v w : W) :
    mk M v w = qf M (ef W v) (ef W w) := by 
  rfl
