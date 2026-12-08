-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.NerveCoh.mdn_modOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:50.357137+00:00
-- url     : https://prove2.me/submissions/051be464-b5fe-47bc-9f5a-31cdd0d05fc8

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_89.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeExOfAcyclic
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
open CategoryTheory Opposite
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NerveCoh
variable {R : Type} [CommRing R]
open GlobalTheory.CatCoh MainStatements.Hodge
variable {C D : Type} [Category.{0} C] [Category.{0} D]
theorem solution (F : C ⥤ CommAlgCat.{0} R) (n : ℕ) (f : Cn F n) : mdn (modOf F) n f = dn F n f := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mdn; try unfold modOf; first | rfl | omega | ring | norm_num | simp_all | grind)
