-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_oneBlockLin_linForm_fa00be0a6a1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:36.595721+00:00
-- url     : https://prove2.me/submissions/2f95dda6-5aa8-4510-afe1-c841ab10721f

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_21.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsOneBlockLinMonomial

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
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (IsMultiHomog IsArithVar mCoordIdeal secM MRing MRingOver)
noncomputable section
variable {K : Type} [Field K] {d : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (i : ℕ)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution (c : 𝓞 K) (j : Fin (i + 1)) :
    oneBlockLin om i (linForm om i c j) = C c * X j := by
  conv_rhs => rw [← om.sum_repr c]
  simp only [linForm, oneBlockLin, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', Int.coe_castRingHom,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
