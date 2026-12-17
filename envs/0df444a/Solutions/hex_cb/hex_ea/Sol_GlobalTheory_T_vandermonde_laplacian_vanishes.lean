-- Prove2me | solution 1 for GlobalTheory.T.vandermonde_laplacian_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:52:22.302551+00:00
-- url     : https://prove2.me/submissions/75fd5e5f-e501-4454-aae4-a877a78023da

import Mathlib
import Definitions.hex_53.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeLaplacianVanishes
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeLaplacianVanishesStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_3e.hex_b8.Thm_GlobalTheory_VdmHarm_vdm_pderiv_sum_and_laplacian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ r : ℕ, ∑ a : Fin r, MvPolynomial.pderiv (some a) (∏ i : Fin r, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X (some i') - MvPolynomial.X (some i)) : MvPolynomial (Option (Fin r)) ℝ) = 0 ∧ ∑ a : Fin r, MvPolynomial.pderiv (some a) (MvPolynomial.pderiv (some a) (∏ i : Fin r, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X (some i') - MvPolynomial.X (some i)) : MvPolynomial (Option (Fin r)) ℝ)) = 0 := by
  first | exact @GlobalTheory.VdmHarm.vdm_pderiv_sum_and_laplacian | exact GlobalTheory.VdmHarm.vdm_pderiv_sum_and_laplacian | (intros; apply GlobalTheory.VdmHarm.vdm_pderiv_sum_and_laplacian <;> assumption)
end _root_.GlobalTheory.T
