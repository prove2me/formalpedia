-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.secMap_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:14:58.1803+00:00
-- url     : https://prove2.me/submissions/3d6a17a8-ace2-4ce1-91a1-67180ea797c7

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open GlobalTheory.EtC.CupSpec
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
namespace GlobalTheory.EtC.Tr
theorem _root_.solution {F G : Shv R} {ι : Type*} (s : Finset ι) (g : ι → (F ⟶ G)) {U : Scheme.{0}} (a : Sec F U) :
    Sec.map (∑ j ∈ s, g j) a = ∑ j ∈ s, Sec.map (g j) a :=
  map_sum (mapHom F G a) g s
end GlobalTheory.EtC.Tr
