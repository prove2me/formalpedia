-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IndefiniteRowSideFullHecke_WmSys_weilForm_apply_533c0b339717
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:32:28.610737+00:00
-- url     : https://prove2.me/submissions/afac0d67-f173-42f1-9a89-dd2c2a4abb78

import Mathlib
import Definitions.hex_0d.hex_1f.Def_GroundTheory_AutomorphicForms_HermitianSpaces
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
open GroundTheory.Automorphic GroundTheory.Heights₂.Theta MeasureTheory TensorProduct NumberField
open scoped NNReal ENNReal SchwartzMap NumberField.AdeleRing
noncomputable section
variable {F E : Type*} [Field F] [CommRing E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {A B : Type*} [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
variable [Module F A] [IsScalarTower F E A]
namespace GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
theorem _root_.solution (ξ : E) (hA : HermL F E A) (hB : HermL F E B) (w w' : A ⊗[E] B) :
    weilForm ξ hA hB w w' = Algebra.trace F E (ξ * tensHerm hA hB w w') := rfl
end GroundTheory.Heights₂.Theta.IndefiniteRowSideFullHecke.WmSys
