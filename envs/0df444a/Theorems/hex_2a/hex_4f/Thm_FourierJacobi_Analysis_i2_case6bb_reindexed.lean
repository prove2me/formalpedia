-- Prove2me | Theorems.hex_2a.hex_4f.Thm_FourierJacobi_Analysis_i2_case6bb_reindexed
-- name    : FourierJacobi.Analysis.i2_case6bb_reindexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:58:57.218454+00:00
-- url     : https://prove2.me/theorems/2a4f2803-fa64-44a9-9ef3-c0f9b97c76d5
-- title:
--   Analysis: i2 case6bb reindexed
-- statement:
--   The Analysis construction uses the i2 case6bb reindexed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L933-L950
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L933-L950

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

theorem FourierJacobi.Analysis.i2_case6bb_reindexed (q t d U V T : ℂ) (n : ℕ) :
    i2SpatialTerm q t d U V T 13 (i2Case6bbEquiv n).val =
      (-q * (1 - t ^ 2) ^ 2 * ((d⁻¹) ^ 1) * t ^ 5 * (T * U) ^ 2 * (T * V) ^ 0 * i2DepthMass q 13) * (t ^ 2) ^ n := by sorry
