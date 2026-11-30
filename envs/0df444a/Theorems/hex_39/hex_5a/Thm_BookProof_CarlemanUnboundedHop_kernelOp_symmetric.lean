-- Prove2me | Theorems.hex_39.hex_5a.Thm_BookProof_CarlemanUnboundedHop_kernelOp_symmetric
-- name    : BookProof.CarlemanUnboundedHop.kernelOp_symmetric
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-03T21:09:04.063315+00:00
-- url     : https://prove2.me/theorems/395ac691-a761-4a85-8e03-0c5e9b4c69ad
-- title:
--   `BookProof.CarlemanUnboundedHop.kernelOp_symmetric` {a : ℕ → ℕ → ℂ} (hk : IsL2Kernel a) : SymmetricOn (lpFiniteModes ℕ) (kernelOp hk)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCarlemanUnboundedHop`.
--
--   `BookProof.CarlemanUnboundedHop.kernelOp_symmetric` {a : ℕ → ℕ → ℂ} (hk : IsL2Kernel a) :
--       SymmetricOn (lpFiniteModes ℕ) (kernelOp hk)
--
--   Formalization note: Lean 4 identifier `BookProof.CarlemanUnboundedHop.kernelOp_symmetric`.

-- Generated from ChapterCarlemanUnboundedHop.lean — theorem BookProof.CarlemanUnboundedHop.kernelOp_symmetric
import Mathlib
import Definitions.hex_be.hex_cb.Def_ChapterCarlemanUnboundedHop
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_d6.hex_63.Def_ChapterKernelBound
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.KernelBound
open BookProof.NavierStokesFlow.DiagonalEsa
open BookProof.NavierStokesFlow.JacobiDeficiency
open BookProof.NavierStokesFlow.LpNat
open BookProof.CarlemanUnboundedHop



open Finset
open BookProof.FarisLavine
open BookProof.NavierStokesFlow

noncomputable section

variable {a : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {A θ Θ : ℕ → ℝ}

theorem BookProof.CarlemanUnboundedHop.kernelOp_symmetric {a : ℕ → ℕ → ℂ} (hk : IsL2Kernel a) :
    SymmetricOn (lpFiniteModes ℕ) (kernelOp hk) := by sorry
