-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.AWLeib.secmap_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:37:26.168507+00:00
-- url     : https://prove2.me/submissions/c404191c-17c1-490e-92bb-89076f2d8ec5

import Definitions.hex_61.hex_6e.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibniz
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AWLeib
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} {ι : Type*} (s : Finset ι) (f : ι → Sec F U) :
    Sec.map φ (∑ i ∈ s, f i) = ∑ i ∈ s, Sec.map φ (f i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
