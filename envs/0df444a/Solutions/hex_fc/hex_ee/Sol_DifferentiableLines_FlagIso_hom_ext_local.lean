-- Prove2me | solution 1 for DifferentiableLines.FlagIso.hom_ext_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:57.645595+00:00
-- url     : https://prove2.me/submissions/09dbbf80-6a31-476f-b45a-29d67e027472

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral
import Theorems.hex_83.hex_ae.Thm_GlobalTheory_hom_ext_of_fromSpecStalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {W Z : Scheme.{0}} {a a' : W ⟶ Z}
    (h : ∀ (S : Type) [CommRing S] [IsLocalRing S] (t : Sp S ⟶ W), t ≫ a = t ≫ a') : a = a' :=
  GlobalTheory.hom_ext_of_fromSpecStalk fun x => @h (W.presheaf.stalk x) _ (W.toLocallyRingedSpace.isLocalRing x) (W.fromSpecStalk x)
end DifferentiableLines.FlagIso
