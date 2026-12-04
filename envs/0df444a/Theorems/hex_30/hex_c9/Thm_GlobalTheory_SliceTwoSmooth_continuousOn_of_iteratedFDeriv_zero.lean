-- Prove2me | Theorems.hex_30.hex_c9.Thm_GlobalTheory_SliceTwoSmooth_continuousOn_of_iteratedFDeriv_zero
-- name    : GlobalTheory.SliceTwoSmooth.continuousOn_of_iteratedFDeriv_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:22:57.61015+00:00
-- url     : https://prove2.me/theorems/30c9a6ae-874e-5480-80b2-99a484d0a944
-- title:
--   Slice Two Smooth: continuous On of iterated FDeriv zero
-- statement:
--   The Slice Two Smooth construction uses the continuous On of iterated FDeriv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L30-L37

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwoSmooth
open Topology Filter
open scoped ContDiff
variable {X P : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
omit [MeasurableSpace X] [OpensMeasurableSpace X] [FiniteDimensional ℝ P]

theorem GlobalTheory.SliceTwoSmooth.continuousOn_of_iteratedFDeriv_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : X → P → F}
    {s : Set (X × P)} (h : ContinuousOn (fun p : X × P => iteratedFDeriv ℝ 0 (H p.1) p.2) s) :
    ContinuousOn (fun p : X × P => H p.1 p.2) s := by sorry
