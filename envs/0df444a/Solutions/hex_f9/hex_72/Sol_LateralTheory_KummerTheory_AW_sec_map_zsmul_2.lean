-- Prove2me | solution 2 for LateralTheory.KummerTheory.AW.sec_map_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:34.459285+00:00
-- url     : https://prove2.me/submissions/b6f9ff45-63ea-487c-9174-ae98bad4181d

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
theorem solution {F G : Shv R} (c : ℤ) (φ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (c • φ) x = c • Sec.map φ x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
