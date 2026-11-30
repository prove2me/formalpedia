-- Prove2me | Theorems.hex_29.hex_85.Thm_GlobalTheory_PerVol_det_perMat
-- name    : GlobalTheory.PerVol.det_perMat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:42.505844+00:00
-- url     : https://prove2.me/theorems/2985fc57-bcc3-5f74-a4b8-2fa5591b7e59
-- title:
--   Per Vol: det per Mat
-- statement:
--   The Per Vol construction uses the det per Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L44-L46

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol

theorem GlobalTheory.PerVol.det_perMat {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) :
    (perMat τ0).det = (τ0.map Complex.im).det := by sorry
