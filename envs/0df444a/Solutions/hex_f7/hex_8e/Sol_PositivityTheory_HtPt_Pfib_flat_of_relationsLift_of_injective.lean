-- Prove2me | solution 1 for PositivityTheory.HtPt.Pfib.flat_of_relationsLift_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:14:53.038325+00:00
-- url     : https://prove2.me/submissions/f0452d06-4f89-4611-8c09-c9a3a97dce88

import Mathlib
import Definitions.hex_f5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealEqBotOfFlatQuotientOfMapMaximalIdeal
import Definitions.hex_60.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PfibRing
import Theorems.hex_50.hex_ed.Thm_PositivityTheory_HtPt_Pfib_lTensor_injective_of_pow_le
import Theorems.hex_8b.hex_98.Thm_PositivityTheory_HtPt_Pfib_relationsLift_of_injective
import Theorems.hex_3a.hex_07.Thm_GlobalTheory_LocalFlat_flat_of_relationsLift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct LinearMap IsLocalRing
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pfib
open GlobalTheory.LocalFlat
variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
namespace PositivityTheory.HtPt.Pfib
theorem _root_.solution [IsNoetherianRing A] (B : Type) [CommRing B]
    [Algebra A B] [IsNoetherianRing B] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    {I : Ideal A} (hI : I.map (algebraMap A B) ≤ Ideal.jacobson ⊥) (hrel : RelationsLift I M)
    (hinj : Function.Injective (I.subtype.lTensor M)) : Module.Flat A M :=
  flat_of_relationsLift B hI fun n =>
    relationsLift_of_injective fun J hJ => lTensor_injective_of_pow_le hrel hinj n J hJ
end PositivityTheory.HtPt.Pfib
