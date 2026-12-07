-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdeleAnn.norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:57.596681+00:00
-- url     : https://prove2.me/submissions/acf8a293-1346-4b01-8da1-8b9b594124e3

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_ed.hex_19.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInfiniteAdelicCharNeOne
import Definitions.hex_28.hex_3b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FactorialTendstoZero
import Definitions.hex_a2.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitaryAnnihilator
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_WeilM_IsUnitaryOn_norm_eq_one
import Theorems.hex_aa.hex_de.Thm_UpperTheory_Reformulated_B_AdelicCharacterNormOne_norm_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleAnn
open GroundTheory.Global
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.AdeleAnn
theorem _root_.solution (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hc : Continuous ψ)
    (hF : ∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) (x : AdeleRing (𝓞 F) F) :
    ‖ψ x‖ = 1 :=
  _root_.UpperTheory.Reformulated.B.AdelicCharacterNormOne.norm_eq_one ψ hc hF x
end GlobalTheory.CompanionTheory.AdeleAnn
