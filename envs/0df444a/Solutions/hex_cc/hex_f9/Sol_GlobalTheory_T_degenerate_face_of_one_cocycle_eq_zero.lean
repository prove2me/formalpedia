-- Prove2me | solution 1 for GlobalTheory.T.degenerate_face_of_one_cocycle_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:32.065724+00:00
-- url     : https://prove2.me/submissions/374ec170-8f4f-412c-80e9-885e4f54cfbd

import Mathlib
import Definitions.hex_73.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFaceOfOneCocycleEqZero
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_09.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFaceOfOneCocycleEqZeroStatement
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_CompanionTheory_HopfC_pr_eq_zero_of_degenerate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) {m : ℕ} (x : Cn F 1) (_ : dn F 1 x = 0) (e : Fin (1 + 1) →o Fin (m + 1)) (_ : e 0 = e 1), pr F e x = 0 := by
  first | exact @GlobalTheory.CompanionTheory.HopfC.pr_eq_zero_of_degenerate | exact GlobalTheory.CompanionTheory.HopfC.pr_eq_zero_of_degenerate | (intros; apply GlobalTheory.CompanionTheory.HopfC.pr_eq_zero_of_degenerate <;> assumption)
end _root_.GlobalTheory.T
