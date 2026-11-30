-- Prove2me | solution 1 for BookProof.FockWeightedSchur.wcol_le
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T09:54:15.589464+00:00
-- url     : https://prove2.me/submissions/f81f8f32-1ff1-4430-9f90-fc5351e0239b

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.wcol_le
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_ac.hex_ce.Thm_BookProof_FockWeightedSchur_sum_le_of_vanishing
import Theorems.hex_8d.hex_2e.Thm_BookProof_FockWeightedSchur_w_pos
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
theorem solution (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col) (hK : WColBound w col K) (j : ℕ)
    (L : Finset ℕ) : ∑ k ∈ L, ‖(col k) j‖ / w k ≤ K := by

  classical
  have hswap : ∀ k, ‖(col k) j‖ = ‖(col j) k‖ := by
    intro k
    rw [hherm j k]
    simp
  rw [Finset.sum_congr rfl fun k _ => by rw [hswap k]]
  refine le_trans (sum_le_of_vanishing (S := (col j).support)
    (fun k => div_nonneg (norm_nonneg _) (w_pos hw k).le) ?_) (hK j)
  intro k hk
  rw [Finsupp.notMem_support_iff.mp hk]
  simp
