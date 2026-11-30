-- Prove2me | Theorems.hex_32.hex_18.Thm_BookProof_DiagonalDGamma_dGamma_diag_essentiallySelfAdjointOn_fockCore
-- name    : BookProof.DiagonalDGamma.dGamma_diag_essentiallySelfAdjointOn_fockCore
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:52:56.832908+00:00
-- url     : https://prove2.me/theorems/32189274-4680-4bc1-8dcb-0e842bc0bb4b
-- title:
--   `BookProof.DiagonalDGamma.dGamma_diag_essentiallySelfAdjointOn_fockCore` (lam : ι → ℝ) (hdense : Dense (Submodule.span ℂ (Set.range E) : Set Hs.carrier)) (D : Submodule ℂ Hs.carrie
-- statement:
--   Prove the following Lean 4 theorem from `ChapterDiagonalDGammaEsa`.
--
--   `BookProof.DiagonalDGamma.dGamma_diag_essentiallySelfAdjointOn_fockCore` (lam : ι → ℝ) (hdense : Dense (Submodule.span ℂ (Set.range E) : Set Hs.carrier)) (D : Submodule ℂ Hs.carrier) (hcore : IsGraphCore D (diagOp hE lam)) : EssentiallySelfAdjointOn (dsCore (fun n : ℕ => fockSectorCore Hs (diagDomain E) D n)) (dGammaCoreOp Hs (diagDomain E) (diagOp hE lam) D)
--
--   Formalization note: Lean 4 identifier `BookProof.DiagonalDGamma.dGamma_diag_essentiallySelfAdjointOn_fockCore`.

-- Generated from ChapterDiagonalDGammaEsa.lean — theorem BookProof.DiagonalDGamma.dGamma_diag_essentiallySelfAdjointOn_fockCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_f1.hex_8a.Def_ChapterDiagonalDGammaEsa
import Definitions.hex_e3.hex_c8.Def_ChapterAbelianDiagonalCountable
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
import Definitions.hex_21.hex_57.Def_ChapterAbelianAtomicCondensation
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_8c.hex_90.Def_ChapterGroupAverageEsa
import Definitions.hex_be.hex_a3.Def_ChapterPermutationSectorEsa
import Definitions.hex_2f.hex_54.Def_ChapterSecondQuantizationCoreEsa
open BookProof.ChapterAbelianDiagonalCountable
open BookProof.DirectSumEsa
open BookProof.GraphCore
open BookProof.TensorCore



open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.TensorCore
open BookProof.SecondQuantizationCore

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier) (A : D₂ →ₗ[ℂ] Hs.carrier)
  {ι : Type*} (e : ι → D₂) (lam : ι → ℝ)
variable {Hs}
variable {E : ι → Hs.carrier} (hE : Orthonormal ℂ E)

theorem BookProof.DiagonalDGamma.dGamma_diag_essentiallySelfAdjointOn_fockCore (lam : ι → ℝ)
    (hdense : Dense (Submodule.span ℂ (Set.range E) : Set Hs.carrier))
    (D : Submodule ℂ Hs.carrier) (hcore : IsGraphCore D (diagOp hE lam)) :
    EssentiallySelfAdjointOn
      (dsCore (fun n : ℕ => fockSectorCore Hs (diagDomain E) D n))
      (dGammaCoreOp Hs (diagDomain E) (diagOp hE lam) D) := by sorry
