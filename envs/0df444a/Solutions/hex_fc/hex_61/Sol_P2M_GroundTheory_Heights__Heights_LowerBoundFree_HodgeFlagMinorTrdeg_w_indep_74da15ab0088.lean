-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_w_indep_74da15ab0088
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:34.655033+00:00
-- url     : https://prove2.me/submissions/caba84d8-6868-43f3-be52-d88a7719535d

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
import Theorems.hex_e0.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_renFr_algebraMap_8c1250716e06
import Theorems.hex_ee.hex_db.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_wpol_indep_0e14e6d6c86c
import Theorems.hex_ca.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_genMatFr_eq_28f9a8516665
import Theorems.hex_ca.hex_45.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivotMinor_map_aa046277a7e1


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
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution : AlgebraicIndependent F (w F Ψ h) := by
  have hw := (wpol_indep F Ψ h).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n))
    (IsFractionRing.injective _ _)
  convert hw using 1
  funext q
  rcases q with ⟨τ, a, b, hab⟩ | ⟨τ, a, b, hab⟩
  · simp only [w, wpol, Function.comp_apply, Sum.elim_inl, IsScalarTower.toAlgHom_apply]
    rw [FlagRatioTrdeg.genMatFr_eq, FlagRatioTrdeg.pivotMinor_map, φA, renFr_algebraMap]
  · simp only [w, wpol, Function.comp_apply, Sum.elim_inr, IsScalarTower.toAlgHom_apply]
    rw [FlagRatioTrdeg.genMatFr_eq, FlagRatioTrdeg.pivotMinor_map, φD, renFr_algebraMap]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
