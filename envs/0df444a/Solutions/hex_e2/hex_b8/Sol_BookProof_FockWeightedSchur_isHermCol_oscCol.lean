-- Prove2me | solution 1 for BookProof.FockWeightedSchur.isHermCol_oscCol
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T11:20:15.666409+00:00
-- url     : https://prove2.me/submissions/93c49e18-c617-474a-adc3-a5de792c382f

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.isHermCol_oscCol
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_61.hex_e1.Thm_BookProof_FockWeightedSchur_oscCol_apply
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockWeightedSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.FockSecondQuantization

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution : IsHermCol oscCol := by

  intro j k
  rw [oscCol_apply, oscCol_apply]
  by_cases h1 : k = j + 1
  · have h2 : ¬(j = k + 1) := by omega
    rw [if_pos h1, if_neg h2, if_pos h1, Complex.conj_ofReal]
    have : ((k : ℝ)) = (j : ℝ) + 1 := by rw [h1]; push_cast; ring
    rw [this]
  · by_cases h2 : j = k + 1
    · rw [if_neg h1, if_pos h2, if_pos h2, Complex.conj_ofReal]
      have : ((j : ℝ)) = (k : ℝ) + 1 := by rw [h2]; push_cast; ring
      rw [this]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      simp
