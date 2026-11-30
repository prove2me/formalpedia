-- Prove2me | Theorems.hex_3d.hex_9a.Thm_BookProof_UnboundedSpectralModel_cayley_symbol_identity_inc
-- name    : BookProof.UnboundedSpectralModel.cayley_symbol_identity_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T13:59:19.918032+00:00
-- url     : https://prove2.me/theorems/3d9a8db0-3599-4d12-8af1-0e8119504100
-- title:
--   `BookProof.UnboundedSpectralModel.cayley_symbol_identity_inc` (T : UnboundedSelfAdjoint H) : coordFn (resOp T) - star (coordFn (resOp T)) - (2 * Complex.I) • (star (coordFn (resOp T))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterUnboundedSpectralModel`.
--
--   `BookProof.UnboundedSpectralModel.cayley_symbol_identity_inc` (T : UnboundedSelfAdjoint H) : coordFn (resOp T) - star (coordFn (resOp T)) - (2 * Complex.I) • (star (coordFn (resOp T)) * coordFn (resOp T)) = (2 * Complex.I) • cayleyFn T
--
--   Formalization note: Lean 4 identifier `BookProof.UnboundedSpectralModel.cayley_symbol_identity_inc`.
--
--   Replaces the unuploadable node `BookProof_UnboundedSpectralModel_cayley_symbol_identity`, whose statement name is already declared inside its published definition bundle; the `_inc` suffix publishes the same statement as its own node.

-- Generated from ChapterUnboundedSpectralModel.lean — theorem BookProof.UnboundedSpectralModel.cayley_symbol_identity_inc
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_fe.hex_56.Def_ChapterAbelianGelfandModel
import Definitions.hex_88.hex_1b.Def_ChapterSpectralMultiplication
import Definitions.hex_ee.hex_6e.Def_ChapterSpectralDirectSum
import Mathlib
import Definitions.hex_9f.hex_b3.Def_ChapterUnboundedSpectralModel
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.UnboundedSpectralModel


noncomputable section

open MeasureTheory Complex
open scoped InnerProductSpace


open BookProof.ChapterUnitaryTransport BookProof.ChapterStoneResolvent
open BookProof.ChapterAbelianGelfandModel BookProof.ChapterSpectralMultiplication
open BookProof.ChapterSpectralDirectSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem BookProof.UnboundedSpectralModel.cayley_symbol_identity_inc (T : UnboundedSelfAdjoint H) :
    coordFn (resOp T) - star (coordFn (resOp T))
        - (2 * Complex.I) • (star (coordFn (resOp T)) * coordFn (resOp T))
      = (2 * Complex.I) • cayleyFn T := by sorry
