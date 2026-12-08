-- Prove2me | solution 3 for GlobalTheory.adicLevelMap_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:10.102473+00:00
-- url     : https://prove2.me/submissions/10ee1117-9040-4a50-b701-784a8dbb99fa

import Mathlib
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u
open GlobalTheory
variable {R : Type u} [CommRing R] (I : Ideal R)
theorem solution (n : ℕ) : adicLevelMap I (le_refl n) = 𝟙 _ := by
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
  | (try unfold adicLevelMap; try unfold le_refl; first | rfl | simp_all | ring | omega | grind | aesop)
