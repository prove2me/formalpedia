-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_mapAlg_02373c15be57
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:42:02.593033+00:00
-- url     : https://prove2.me/submissions/ba091481-71cb-44ce-86b7-8a73a2d8f398

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg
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
variable (F : Type) [Field F] (Ψ : Type)
variable {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution {K L : Type} [CommRing K] [CommRing L] [Algebra F K] [Algebra F L] {m : ℕ}
    (f : K →ₐ[F] L) (M : Matrix (Fin m) (Fin m) K) (a : Fin (m - 1)) (b : Fin m) :
    pivotMinor (M.map f) a b = f (pivotMinor M a b) :=
  FlagRatioTrdeg.pivotMinor_map (f : K →+* L) M a b
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
