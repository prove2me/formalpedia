-- Prove2me | Theorems.hex_42.hex_ae.Thm_GlobalTheory_MeanDual_hasFDerivAt_inv
-- name    : GlobalTheory.MeanDual.hasFDerivAt_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:45:06.60872+00:00
-- url     : https://prove2.me/theorems/42ae94cc-a96d-5fc6-9f95-acee042c8775
-- title:
--   Mean Dual: has FDeriv At inv
-- statement:
--   The Mean Dual construction uses the has FDeriv At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanTraceFormDualLattice.lean#L61-L65

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_53.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetMatrixSandwichLinearMapStatement
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeTraceDualAndTraceDualTraceDualStatement
import Definitions.hex_da.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceFormDualTranslatedLatticeEqInverseTransposeStatement
import Definitions.hex_7d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.MeanDual
open GlobalTheory GlobalTheory.MeanDual

theorem GlobalTheory.MeanDual.hasFDerivAt_inv {j : ℕ} (A : Fin j → Fin j → ℂ) (hA : (Matrix.of A).det ≠ 0) :
    ∃ L : (Fin j → Fin j → ℂ) →L[ℝ] (Fin j → Fin j → ℂ),
      (∀ h, Matrix.of (L h) = -(Matrix.of A)⁻¹ * Matrix.of h * (Matrix.of A)⁻¹) ∧
      HasFDerivAt (fun (x : Fin j → Fin j → ℂ) a b => (Matrix.of x)⁻¹ a b) L A := by sorry
