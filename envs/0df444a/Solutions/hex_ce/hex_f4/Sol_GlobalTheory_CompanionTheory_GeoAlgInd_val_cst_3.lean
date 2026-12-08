-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GeoAlgInd.val_cst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:38:31.380326+00:00
-- url     : https://prove2.me/submissions/a499cdd1-1ff8-4771-871c-d6f4fa9fbf44

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
theorem solution {K : Type} [Field K] {N : ℕ} (g : MvPolynomial (Fin (N + 1)) K) (a : K) :
    (cst g a).val = algebraMap K (Localization (Submonoid.powers g)) a := by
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
  | (try unfold cst; try unfold val; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
