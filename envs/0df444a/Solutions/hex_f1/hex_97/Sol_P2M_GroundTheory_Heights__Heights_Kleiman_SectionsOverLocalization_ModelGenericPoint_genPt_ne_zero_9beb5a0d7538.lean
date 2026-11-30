-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_genPt_ne_zero_9beb5a0d7538
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:10.441901+00:00
-- url     : https://prove2.me/submissions/0ba67a1c-e0cb-48b8-a833-8dae01fb61d0

import Mathlib
import Definitions.hex_33.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreSide
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Theorems.hex_dc.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_aeval_genPt_eq_zero_569a92072629

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelGenericPoint
variable {O : Type} [CommRing O] {K : Type} {ι : K → Type} (P : Ideal (NumbersDVR.MRing ι O))
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelGenericPoint
theorem _root_.solution (p : Σ k, ι k) : genPt P p ≠ 0 ↔ (X p : NumbersDVR.MRing ι O) ∉ P := by
  rw [Ne, ← aeval_genPt_eq_zero, aeval_X]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelGenericPoint
