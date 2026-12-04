-- Prove2me | solution 1 for P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_subscheme__comp_preimageOpens___comp_hom_9a5e14078df8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:51.911599+00:00
-- url     : https://prove2.me/submissions/ddd010fa-5599-4a34-8b82-e25be248b0ee

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_76.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Theorems.hex_41.hex_4e.Thm_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_comapSubschemeIso_hom_comp
import Theorems.hex_62.hex_fc.Thm_P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.comapSubschemeIso_hom_comp
attribute [reassoc] FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.preimageOpens_ι_comp_hom

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
namespace FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
theorem _root_.solution {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (preimageOpensIso e U).hom).subschemeι ≫ (preimageOpens e U).ι ≫ e.hom
      = (comapSubschemeIso (preimageOpensIso e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [preimageOpens_ι_comp_hom, ← Category.assoc, ← comapSubschemeIso_hom_comp, Category.assoc]
end FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
