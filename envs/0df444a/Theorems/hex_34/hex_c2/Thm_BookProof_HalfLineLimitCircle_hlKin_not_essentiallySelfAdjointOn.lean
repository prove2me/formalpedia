-- Prove2me | Theorems.hex_34.hex_c2.Thm_BookProof_HalfLineLimitCircle_hlKin_not_essentiallySelfAdjointOn
-- name    : BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:57:28.594988+00:00
-- url     : https://prove2.me/theorems/34c24e43-9c2b-4ea5-ace7-67f89deb2eec
-- title:
--   `BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn` : ¬ EssentiallySelfAdjointOn hlCore hlKin
-- statement:
--   Prove the following Lean 4 theorem from `ChapterHalfLineLimitCircle`.
--
--   `BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn` : ¬ EssentiallySelfAdjointOn hlCore hlKin
--
--   Formalization note: Lean 4 identifier `BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn`.

-- Generated from ChapterHalfLineLimitCircle.lean — theorem BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_54.hex_f4.Def_ChapterHalfLineLimitCircle
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HalfLineLimitCircle



open MeasureTheory Set BookProof.FarisLavine

noncomputable section

local notation "smoothTop" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem BookProof.HalfLineLimitCircle.hlKin_not_essentiallySelfAdjointOn : ¬ EssentiallySelfAdjointOn hlCore hlKin := by sorry
