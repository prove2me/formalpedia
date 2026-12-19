-- Prove2me | solution 1 for UpperTheory.Gal.InertialTypesAlt.JD_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T02:48:25.955472+00:00
-- url     : https://prove2.me/submissions/e0db590f-43ff-4531-9c05-4e4af683e687

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
import Definitions.hex_84.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_HasTypeVecIff
import Definitions.hex_93.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchCut
import Definitions.hex_0c.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_NumberField
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Shin
open GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.V.Published UpperTheory.CBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt
variable {F : Type} [Field F]
namespace UpperTheory.Gal.InertialTypesAlt
theorem _root_.solution (θ : AlgebraicClosure F →* ℂ) (p : ℕ × ℕ) (D L : List (ℕ × ℕ)) (n : ℕ) :
    JD θ (p :: D) L n = hc p.1 (deg D + deg L) (detc θ p.1 p.2) (JD θ D L (deg D + deg L)) n := rfl
end UpperTheory.Gal.InertialTypesAlt
