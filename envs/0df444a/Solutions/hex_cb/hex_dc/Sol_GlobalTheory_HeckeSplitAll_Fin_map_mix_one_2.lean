-- Prove2me | solution 2 for GlobalTheory.HeckeSplitAll.Fin.map_mix_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:15:11.336283+00:00
-- url     : https://prove2.me/submissions/90eeccc5-7939-402e-8204-ad000502ef87

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinPartOneMulInvMemHeckeSplitCongruence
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
theorem solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {f : A} (h : φ f = 1) (x : A) :
    φ (f * x + (1 - f)) = φ x ∧ φ (f + (1 - f) * x) = 1 := by
  constructor
  · rw [map_add, map_mul, map_sub, map_one, h]; ring
  · rw [map_add, map_mul, map_sub, map_one, h]; ring
