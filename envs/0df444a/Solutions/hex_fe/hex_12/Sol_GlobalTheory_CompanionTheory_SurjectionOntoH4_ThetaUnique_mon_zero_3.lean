-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaUnique.mon_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:43.986841+00:00
-- url     : https://prove2.me/submissions/0d5a9133-3e72-423c-85c0-658c5be547d0

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_a3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaUnique
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}
theorem solution (M : AddSubmonoid (Gam n d)) : mon K (0 : Gam n d) M.zero_mem = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Gam; try unfold M.zero_mem; first | rfl | simp_all | ring | omega | grind | aesop)
