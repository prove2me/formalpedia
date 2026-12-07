-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.Fin.mul_part_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:16:38.618389+00:00
-- url     : https://prove2.me/submissions/97ce7375-7b3a-46e5-b255-de85b1d9b222

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Fin
open GlobalTheory.IdemSupport
variable {D : D7} {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E}
namespace GlobalTheory.HeckeSplitAll.Fin
theorem _root_.solution {A : Type} [CommRing A] {e : A} (he : e * e = e) (x : Aˣ) :
    ((x * (part he x)⁻¹ : Aˣ) : A) = e + (1 - e) * x := by
  change (x : A) * (e * (x⁻¹ : Aˣ) + (1 - e)) = _
  linear_combination e * x.mul_inv
end GlobalTheory.HeckeSplitAll.Fin
