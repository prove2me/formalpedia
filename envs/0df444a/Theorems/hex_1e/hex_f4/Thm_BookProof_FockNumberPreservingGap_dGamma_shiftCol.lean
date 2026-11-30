-- Prove2me | Theorems.hex_1e.hex_f4.Thm_BookProof_FockNumberPreservingGap_dGamma_shiftCol
-- name    : BookProof.FockNumberPreservingGap.dGamma_shiftCol
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:28:18.35338+00:00
-- url     : https://prove2.me/theorems/1ef45f3c-7f09-460a-9293-52079f6dde8c
-- title:
--   `BookProof.FockNumberPreservingGap.dGamma_shiftCol` (col : ℕ → (ℕ →₀ ℂ)) (mu : ℝ) (u : FockAlg) : dGamma (shiftCol col mu) u = dGamma col u - ((mu : ℝ) : ℂ) • dGamma numberCol u
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockNumberPreservingGap`.
--
--   `BookProof.FockNumberPreservingGap.dGamma_shiftCol` (col : ℕ → (ℕ →₀ ℂ)) (mu : ℝ) (u : FockAlg) : dGamma (shiftCol col mu) u = dGamma col u - ((mu : ℝ) : ℂ) • dGamma numberCol u
--
--   Formalization note: Lean 4 identifier `BookProof.FockNumberPreservingGap.dGamma_shiftCol`.

-- Generated from ChapterFockNumberPreservingGap.lean — theorem BookProof.FockNumberPreservingGap.dGamma_shiftCol
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.FockNumberPreservingGap


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FarisLavine BookProof.NavierStokesFlow

theorem BookProof.FockNumberPreservingGap.dGamma_shiftCol (col : ℕ → (ℕ →₀ ℂ)) (mu : ℝ) (u : FockAlg) :
    dGamma (shiftCol col mu) u
      = dGamma col u - ((mu : ℝ) : ℂ) • dGamma numberCol u := by sorry
