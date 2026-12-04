-- Prove2me | Theorems.hex_40.hex_46.Thm_P2M_GlobalTheory_SliceTwoSmooth_iteratedFDeriv_fderiv_eq__c9e3febd20bb
-- name    : P2M_GlobalTheory_SliceTwoSmooth_iteratedFDeriv_fderiv_eq__c9e3febd20bb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:05.416041+00:00
-- url     : https://prove2.me/theorems/4046e650-5224-52b0-bde7-a3c336ed6012
-- title:
--   P2 M Global Theory Slice Two Smooth iterated FDeriv fderiv eq  c9e3febd20bb: P2 M Global Theory Slice Two Smooth iterated FDeriv fderiv eq  c9e3febd20bb
-- statement:
--   The P2 M Global Theory Slice Two Smooth iterated FDeriv fderiv eq  c9e3febd20bb construction uses the P2 M Global Theory Slice Two Smooth iterated FDeriv fderiv eq  c9e3febd20bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermSliceCuspForm.lean#L22-L26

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
omit [FiniteDimensional ℝ P]

theorem P2M_GlobalTheory_SliceTwoSmooth_iteratedFDeriv_fderiv_eq__c9e3febd20bb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : P → F) (m : ℕ) (x : P) :
    iteratedFDeriv ℝ m (fderiv ℝ f) x =
      (continuousMultilinearCurryRightEquiv' ℝ m P F) (iteratedFDeriv ℝ (m + 1) f x) := by sorry

alias «GlobalTheory».«SliceTwoSmooth».«iteratedFDeriv_fderiv_eq'» := P2M_GlobalTheory_SliceTwoSmooth_iteratedFDeriv_fderiv_eq__c9e3febd20bb
