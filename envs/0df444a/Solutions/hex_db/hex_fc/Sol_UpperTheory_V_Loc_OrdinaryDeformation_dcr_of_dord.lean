-- Prove2me | solution 1 for UpperTheory.V.Loc.OrdinaryDeformation.dcr_of_dord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:59.066274+00:00
-- url     : https://prove2.me/submissions/6e898dac-8b88-45e2-95e0-0b246b53fb98

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
import Definitions.hex_a5.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalConjugation
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Theorems.hex_9a.hex_4d.Thm_UpperTheory_V_Loc_OrdinaryDeformation_congOne_iff
import Theorems.hex_df.hex_f2.Thm_UpperTheory_V_Loc_OrdinaryDeformation_dcr_conj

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
variable [Algebra O E]
namespace UpperTheory.V.Loc.OrdinaryDeformation
theorem _root_.solution {π : B →+* E} {r : GQ l →* GG 3 B} (hr : D.InDord π r) : D.InDcr π r := by
  obtain ⟨u, n, hu, hn, -, rfl⟩ := hr
  exact dcr_conj hu.toInDcrAt n ((congOne_iff π n).1 hn)
end UpperTheory.V.Loc.OrdinaryDeformation
