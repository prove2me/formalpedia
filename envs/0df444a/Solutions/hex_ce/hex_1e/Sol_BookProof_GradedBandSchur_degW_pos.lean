-- Prove2me | solution 1 for BookProof.GradedBandSchur.degW_pos
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T16:48:20.062098+00:00
-- url     : https://prove2.me/submissions/c0378601-41c0-47d1-993b-7ff16b3c1960

-- Generated from ChapterGradedBandSchurEsa.lean — solution of BookProof.GradedBandSchur.degW_pos
import Mathlib
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Theorems.hex_82.hex_61.Thm_BookProof_GradedBandSchur_degW_ge_one
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.GradedBandSchur




open BookProof.FockSecondQuantization BookProof.FockSchur BookProof.FockWeightedSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow

noncomputable section

variable {col : ℕ → (ℕ →₀ ℂ)} {deg : ℕ → ℕ} {D M : ℕ} {C : ℝ}

variable {col : ℕ → (ℕ →₀ ℂ)} {deg : ℕ → ℕ} {D M : ℕ} {C : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (deg : ℕ → ℕ) (k : ℕ) : 0 < degW deg k := lt_of_lt_of_le zero_lt_one (degW_ge_one deg k)
