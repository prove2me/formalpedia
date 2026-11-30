-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Segre_hyp_0df0050c7a2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:21.327718+00:00
-- url     : https://prove2.me/submissions/e6872de0-7235-4fb4-9dc9-7f7bd5a7e59b

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Theorems.hex_c4.hex_23.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_proj_isDualGen_6502e4a8f478
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_pt_projVar_818d68d26c19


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
namespace Segre
theorem _root_.solution (F : Type*) [Field F] :
    IsProjVarF (mcIdeal F (ptCoord (Ω := F))) 0 ∧
      Nonempty (FullFlag F (ptCoord (Ω := F)) (frameBundle F (mseg ptCoord) (Pi.basisFun F (Fin 2)))) ∧
      IsDualGen F (ptCoord (Ω := F)) (frameBundle F (mseg ptCoord) (Pi.basisFun F (Fin 2))) 0
        (fun j : Fin 2 => (LinearMap.proj j : (Fin 2 → F) →ₗ[F] F)) :=
  ⟨pt_projVar F, ⟨stdFlag F ptCoord⟩, proj_isDualGen F ptCoord⟩
end Segre
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
