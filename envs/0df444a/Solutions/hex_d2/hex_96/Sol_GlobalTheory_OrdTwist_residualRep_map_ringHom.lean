-- Prove2me | solution 1 for GlobalTheory.OrdTwist.residualRep_map_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:56:51.441843+00:00
-- url     : https://prove2.me/submissions/d4c93b5d-3575-4c1f-842b-b6ffe04985fd

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_8d.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsTypeAndIsLocallyCrystallineRz
import Definitions.hex_ef.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ContinuousUnitsInvOfContinuousCoeFiniteQpAlgebra
import Definitions.hex_fa.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineTwistByUnramifiedCharacter
import Theorems.hex_2b.hex_b5.Thm_GlobalTheory_OrdTwist_tor_map
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
noncomputable section
open GlobalTheory GlobalTheory.OrdTwist
namespace GlobalTheory.OrdTwist
theorem _root_.solution {G R S : Type} [Group G] [CommRing R] [CommRing S] (f : R →+* S) (η : G →* ℤˣ) (ψ : G →* Rˣ) :
    (GG.map f).comp (r0 η ψ) = r0 η ((Units.map (f : R →* S)).comp ψ) := by
  ext1 g
  refine SemidirectProduct.ext ?_ ?_
  · exact tor_map f (ψ g)
  · rfl
end GlobalTheory.OrdTwist
