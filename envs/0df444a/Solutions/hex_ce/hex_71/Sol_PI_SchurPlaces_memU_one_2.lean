-- Prove2me | solution 2 for PI.SchurPlaces.memU_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:10.494327+00:00
-- url     : https://prove2.me/submissions/5edcc1b3-ae47-42de-b4eb-d9181713dbb9

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
open PI PI.SchurPlaces
theorem solution (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ UJset (allPos k) := by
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
  | (try unfold UJset; try unfold allPos; first | rfl | simp_all | ring | omega | grind | aesop)
