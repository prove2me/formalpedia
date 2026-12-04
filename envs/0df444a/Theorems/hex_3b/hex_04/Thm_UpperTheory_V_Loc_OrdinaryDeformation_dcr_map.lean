-- Prove2me | Theorems.hex_3b.hex_04.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_map
-- name    : UpperTheory.V.Loc.OrdinaryDeformation.dcr_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:45.179732+00:00
-- url     : https://prove2.me/theorems/3b04397c-019c-57f7-871f-6eff2d6dffd2
-- title:
--   Ordinary Deformation: dcr map
-- statement:
--   The Ordinary Deformation construction uses the dcr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdinaryDeformation.lean#L200-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdinaryDeformation.lean#L200-L224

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
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O)
variable {D} {B B' C E : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B]
  [CommRing B'] [Algebra ℚ_[l] B'] [Module.Finite ℚ_[l] B'] [CommRing C] [Algebra ℚ_[l] C] [Module.Finite ℚ_[l] C]
  [CommRing E] {r₁ : GQ l →* GG 3 E}

theorem UpperTheory.V.Loc.OrdinaryDeformation.dcr_map (f : B →ₐ[ℚ_[l]] B') (hf : Function.Surjective f) {π : B →+* E} {π' : B' →+* E}
    (hπ : π'.comp (f : B →+* B') = π) {r : GQ l →* GG 3 B} (hr : D.InDcrAt π r₁ r) :
    D.InDcrAt π' r₁ ((GG.map (f : B →+* B')).comp r) := by sorry
