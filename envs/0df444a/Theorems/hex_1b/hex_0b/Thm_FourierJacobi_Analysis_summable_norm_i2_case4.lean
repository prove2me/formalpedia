-- Prove2me | Theorems.hex_1b.hex_0b.Thm_FourierJacobi_Analysis_summable_norm_i2_case4
-- name    : FourierJacobi.Analysis.summable_norm_i2_case4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:12:12.375628+00:00
-- url     : https://prove2.me/theorems/1b0bd53a-a8ff-4efa-90bd-3d654d64abe8
-- title:
--   Analysis: summable norm i2 case4
-- statement:
--   The Analysis construction uses the summable norm i2 case4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L639-L646
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L639-L646

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_fe.hex_90.Def_FourierJacobi_Analysis_I2Convergence
import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem FourierJacobi.Analysis.summable_norm_i2_case4 (q t d U V T : ℂ)
    (hP : ‖d * T * V * t‖ < 1)
    (hE : ‖(T * V) ^ 2 * t ^ 2‖ < 1)
    (hF : ‖T * U * t ^ 2‖ < 1) :
    Summable (fun p : I2SpatialRow 7 => ‖i2SpatialTerm q t d U V T 7 p.val‖) := by sorry
