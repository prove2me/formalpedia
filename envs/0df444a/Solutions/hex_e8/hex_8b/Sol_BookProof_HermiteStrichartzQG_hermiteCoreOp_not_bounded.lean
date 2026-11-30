-- Prove2me | solution 1 for BookProof.HermiteStrichartzQG.hermiteCoreOp_not_bounded
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T20:45:04.612915+00:00
-- url     : https://prove2.me/submissions/531250d6-009d-42b6-a822-cca429fecf96

-- Generated from ChapterStrichartzHermiteQG.lean — solution of BookProof.HermiteStrichartzQG.hermiteCoreOp_not_bounded
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Theorems.hex_04.hex_39.Thm_BookProof_HermiteStrichartzQG_hermiteLp_mem_hermiteCore
import Theorems.hex_18.hex_da.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_hermiteLp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
open BookProof.HermiteStrichartzQG




open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized
open BookProof.HermiteCore

set_option maxHeartbeats 1000000 in
theorem solution (lam : ℕ → ℝ) (hlam : ∀ C : ℝ, ∃ n, C < |lam n|) :
    ¬ ∃ C : ℝ, ∀ f : hermiteCore, ‖hermiteCoreOp lam f‖ ≤ C * ‖(f : L2R)‖ := by

  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := hlam C
  have hnorm : ‖hermiteLp n‖ = 1 := by
    simpa using orthonormal_hermiteLp.norm_eq_one n
  have h := hC ⟨hermiteLp n, hermiteLp_mem_hermiteCore n⟩
  rw [hermiteCoreOp_hermiteLp, norm_smul] at h
  simp only [hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  exact absurd h (not_le.mpr hn)
