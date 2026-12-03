-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T04:51:40.764577+00:00
-- url     : https://prove2.me/submissions/ae2c2e23-3710-48f1-8d38-df60f5cca099

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Theorems.hex_ca.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivotMinor_map_aa046277a7e1
import Theorems.hex_ca.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatFr_eq_28f9a8516665
import Theorems.hex_51.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pol_indep_820440fd1a6e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
theorem _root_.solution (F : Type) [Field F] (Ψ : Type) (n : ℕ) :
    AlgebraicIndependent F (fun q : PivotIdxLe Ψ n => pivotMinor (genMatFr F Ψ n q.1) q.2.1 q.2.2.1) := by
  have h := (pol_indep F Ψ n).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n))
    (IsFractionRing.injective _ _)
  convert h using 1
  funext q
  rw [Function.comp_apply, genMatFr_eq, pivotMinor_map]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg
