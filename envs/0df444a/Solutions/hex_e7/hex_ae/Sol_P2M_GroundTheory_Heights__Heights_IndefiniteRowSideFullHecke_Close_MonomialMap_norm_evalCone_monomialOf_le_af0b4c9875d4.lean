-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_MonomialMap_norm_evalCone_monomialOf_le_af0b4c9875d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:51.813205+00:00
-- url     : https://prove2.me/submissions/6b5686dc-0e55-4c10-9d29-9963237ae7d2

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_dd.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsWeightedHomogeneousMonomialOf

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
omit [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
theorem _root_.solution (z : Cone n ℂ) (μ : Coord n → ℕ) (hμ : ∀ k, ∑ i, μ ⟨k, i⟩ = 1) :
    ‖evalCone z (monomialOf μ)‖ ≤ (HermLine.standard n).metric z := by
  have he : evalCone z (monomialOf μ) = ∏ v, z v.1 v.2 ^ μ v := by
    simp [evalCone, monomialOf, eval₂_prod, eval₂_pow]
  rw [he, norm_prod]
  show ∏ v, ‖z v.1 v.2 ^ μ v‖ ≤ ∏ k, l2Norm (z k)
  calc ∏ v, ‖z v.1 v.2 ^ μ v‖ ≤ ∏ v : Coord n, l2Norm (z v.1) ^ μ v :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun v _ ↦ by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_l2Norm _ _) _
    _ = ∏ k, l2Norm (z k) := by
        rw [Fintype.prod_sigma]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        dsimp only
        rw [Finset.prod_pow_eq_pow_sum, hμ k, pow_one]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.MonomialMap
