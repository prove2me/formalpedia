-- Prove2me | Theorems.hex_2e.hex_62.Thm_GlobalTheory_T_volume_period_torus_eq_det_imaginary
-- name    : GlobalTheory.T.volume_period_torus_eq_det_imaginary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:40:06.12098+00:00
-- url     : https://prove2.me/theorems/2e62525c-225d-4071-9949-52f48bc2386e
-- title:
--   T: volume period torus eq det imaginary
-- statement:
--   The T construction uses the volume period torus eq det imaginary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginaryStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginaryStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.volume_period_torus_eq_det_imaginary : ∀ {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ), volume (per τ0 '' Set.Icc (0 : Fl g) 1) = ENNReal.ofReal |(τ0.map Complex.im).det| := by sorry
