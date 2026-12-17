-- Prove2me | solution 1 for P2M_GlobalTheory_VdmApolarPair_apolar_smul_left__8ad88a420836
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:45:30.498482+00:00
-- url     : https://prove2.me/submissions/be4a2612-2816-415c-b946-bc5ab3cdcb28

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeLaplacianVanishesStatement
import Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivative
import Theorems.hex_e8.hex_49.Thm_P2M_GlobalTheory_VdmApolarPair_apolar_comm__73548aa294d7
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul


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
noncomputable section
open GlobalTheory GlobalTheory.VdmApolarPair
open MvPolynomial
variable {ν : Type} [Fintype ν]
namespace GlobalTheory.VdmApolarPair
theorem _root_.solution (c : ℝ) (P D : MvPolynomial ν ℝ) : apolar (c • P) D = c * apolar P D := by
  rw [apolar_comm', map_smul, apolar_comm', smul_eq_mul]
end GlobalTheory.VdmApolarPair
