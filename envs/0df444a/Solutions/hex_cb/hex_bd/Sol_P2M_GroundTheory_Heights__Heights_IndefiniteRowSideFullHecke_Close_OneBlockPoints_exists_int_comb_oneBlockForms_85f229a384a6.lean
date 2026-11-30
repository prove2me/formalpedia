-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_exists_int_comb_oneBlockForms_85f229a384a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:33:03.804733+00:00
-- url     : https://prove2.me/submissions/4b903aae-0edb-42b2-911c-47cd360245d6

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_a2.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_smul_oneBlockForms_apply_d76ba91a65ed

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
variable {K : Type} [Field K] [NumberField K] {e r : ℕ}
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution (om : Module.Basis (Fin (e + 1)) ℤ (𝓞 K))
    (u : Fin (r + 1) → K) (hu : ∀ j, IsIntegral ℤ (u j)) :
    ∃ c : Fin (oneBlockSize e r + 1) → ℤ, ∑ p, c p • oneBlockForms om p = u := by
  let s : Fin (r + 1) → 𝓞 K := fun j ↦ ⟨u j, hu j⟩
  refine ⟨fun p ↦ om.repr (s (oneBlockIndex e r p).2) (oneBlockIndex e r p).1, ?_⟩
  funext j
  rw [sum_smul_oneBlockForms_apply]
  simp only [Equiv.apply_symm_apply]
  have h := congrArg (algebraMap (𝓞 K) K) (om.sum_repr (s j))
  simp only [map_sum, map_zsmul] at h
  exact h
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
