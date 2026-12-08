-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.AdmGL.continuous_unblk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:24.094846+00:00
-- url     : https://prove2.me/submissions/c7cb05b6-6b47-48cf-a970-fcdfddb0a7b0

import Mathlib
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}
theorem solution (e : Fin a × ι ≃ Fin n) : Continuous (unblk e) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold unblk; first | fun_prop | continuity | measurability | simp_all | aesop)
