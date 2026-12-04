-- Prove2me | Theorems.hex_2a.hex_43.Thm_UpperTheory_V_Loc_OrdinaryDeformation_glue_hom
-- name    : UpperTheory.V.Loc.OrdinaryDeformation.glue_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:33.594651+00:00
-- url     : https://prove2.me/theorems/2a43dd00-e94d-5c95-ad07-b334b2c5665b
-- title:
--   Ordinary Deformation: glue hom
-- statement:
--   The Ordinary Deformation construction uses the glue hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdinaryDeformation.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdinaryDeformation.lean#L67-L81

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation
variable {G R S T U : Type} [Group G] [CommRing R] [CommRing S] [CommRing T] [CommRing U] {m : ℕ}

theorem UpperTheory.V.Loc.OrdinaryDeformation.glue_hom (f₁ : R →+* S) (f₂ : R →+* T) (q₁ : S →+* U) (q₂ : T →+* U)
    (hf : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y → x = y)
    (hq : ∀ s t, q₁ s = q₂ t → ∃ x, f₁ x = s ∧ f₂ x = t) (r₁ : G →* GG m S) (r₂ : G →* GG m T)
    (h : (GG.map q₁).comp r₁ = (GG.map q₂).comp r₂) :
    ∃ r : G →* GG m R, (GG.map f₁).comp r = r₁ ∧ (GG.map f₂).comp r = r₂ := by sorry
