-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeForm_sum_zsmul_5d159962edbd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:08.908577+00:00
-- url     : https://prove2.me/submissions/721a945a-aadf-4198-bdf6-68510731dc4f

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution {ι : Type*} [Fintype ι] {m : ℕ} (c : ι → ℤ) (u : ι → Fin m → K) :
    ∑ i, c i • latticeForm (u i) = latticeForm (∑ i, c i • u i) := by
  simp only [latticeForm, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul,
    Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
