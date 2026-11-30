-- Prove2me | Theorems.hex_24.hex_59.Thm_BookProof_BrstUnboundedLeakage_norm_omega_stoneU_eq
-- name    : BookProof.BrstUnboundedLeakage.norm_omega_stoneU_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:30:48.349003+00:00
-- url     : https://prove2.me/theorems/2459b4ea-bf0c-47a1-a90e-2abed39c689a
-- title:
--   `BookProof.BrstUnboundedLeakage.norm_omega_stoneU_eq` {Om : H →L[ℂ] H} (hcomm : ∀ (s : ℝ) (y : H), Om (T.stoneU s y) = T.stoneU s (Om y)) (t : ℝ) (x : H) : ‖Om (T.stoneU t x)‖ = ‖O
-- statement:
--   Prove the following Lean 4 theorem from `ChapterBrstUnboundedLeakage`.
--
--   `BookProof.BrstUnboundedLeakage.norm_omega_stoneU_eq` {Om : H →L[ℂ] H} (hcomm : ∀ (s : ℝ) (y : H), Om (T.stoneU s y) = T.stoneU s (Om y)) (t : ℝ) (x : H) : ‖Om (T.stoneU t x)‖ = ‖Om x‖
--
--   Formalization note: Lean 4 identifier `BookProof.BrstUnboundedLeakage.norm_omega_stoneU_eq`.

-- Generated from ChapterBrstUnboundedLeakage.lean — theorem BookProof.BrstUnboundedLeakage.norm_omega_stoneU_eq
import Definitions.hex_bb.hex_95.Def_ChapterBrstTruncationLeakage
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_74.hex_5b.Def_ChapterBrstUnboundedLeakage
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
open BookProof.BrstUnboundedLeakage


open NormedSpace Filter Topology
open scoped InnerProductSpace


open BookProof.BrstLeakage BookProof.ChapterStoneResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : UnboundedSelfAdjoint H)

theorem BookProof.BrstUnboundedLeakage.norm_omega_stoneU_eq {Om : H →L[ℂ] H}
    (hcomm : ∀ (s : ℝ) (y : H), Om (T.stoneU s y) = T.stoneU s (Om y)) (t : ℝ) (x : H) :
    ‖Om (T.stoneU t x)‖ = ‖Om x‖ := by sorry
