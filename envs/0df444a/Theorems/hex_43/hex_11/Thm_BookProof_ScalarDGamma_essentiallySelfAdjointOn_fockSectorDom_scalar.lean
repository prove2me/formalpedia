-- Prove2me | Theorems.hex_43.hex_11.Thm_BookProof_ScalarDGamma_essentiallySelfAdjointOn_fockSectorDom_scalar
-- name    : BookProof.ScalarDGamma.essentiallySelfAdjointOn_fockSectorDom_scalar
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-25T02:15:34.121792+00:00
-- url     : https://prove2.me/theorems/4311af6a-e139-4957-a2e0-41001c0eaf85
-- title:
--   `BookProof.ScalarDGamma.essentiallySelfAdjointOn_fockSectorDom_scalar` (n : ℕ) : EssentiallySelfAdjointOn (fockSectorDom Hs ⊤ n) (fockSectorOp Hs ⊤ (scalarOp Hs c) n)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalarDGammaEsa`.
--
--   `BookProof.ScalarDGamma.essentiallySelfAdjointOn_fockSectorDom_scalar` (n : ℕ) : EssentiallySelfAdjointOn (fockSectorDom Hs ⊤ n) (fockSectorOp Hs ⊤ (scalarOp Hs c) n)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalarDGamma.essentiallySelfAdjointOn_fockSectorDom_scalar`.

-- Generated from ChapterScalarDGammaEsa.lean — theorem BookProof.ScalarDGamma.essentiallySelfAdjointOn_fockSectorDom_scalar
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Mathlib
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_45.hex_72.Def_ChapterScalarDGammaEsa
open BookProof.TensorCore
open BookProof.ScalarDGamma



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.SecondQuantizationCore

noncomputable section

variable (Hs : IPSpace) (c : ℝ)

theorem BookProof.ScalarDGamma.essentiallySelfAdjointOn_fockSectorDom_scalar (n : ℕ) :
    EssentiallySelfAdjointOn (fockSectorDom Hs ⊤ n) (fockSectorOp Hs ⊤ (scalarOp Hs c) n) := by sorry
