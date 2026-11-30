-- Prove2me | solution 1 for GlobalTheory.EtC.TwMulSurj.good_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:03:50.380848+00:00
-- url     : https://prove2.me/submissions/b44a7e85-25e1-4836-958d-673add6374fa

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulDegreeZeroLocallySurjective
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_EtC_TwMulSurj_loc_mono
import Theorems.hex_62.hex_96.Thm_GlobalTheory_EtC_TwMulSurj_loc_and
import Theorems.hex_d0.hex_af.Thm_GlobalTheory_EtC_TwMulSurj_smap_add
import Theorems.hex_64.hex_77.Thm_GlobalTheory_EtC_TwMulSurj_sres_add
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_4d.hex_a7.Thm_GlobalTheory_EtC_loc_and
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_2b.hex_59.Thm_GlobalTheory_TwSec_loc_and
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TwMulSurj
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.TwMulSurj
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} {x x' : Sec G U} (h : Good φ U x) (h' : Good φ U x') :
    Good φ U (x + x') :=
  loc_mono (loc_and h h') fun _ g ⟨⟨z, hz⟩, ⟨z', hz'⟩⟩ => ⟨z + z', by rw [smap_add, sres_add, hz, hz']⟩
end GlobalTheory.EtC.TwMulSurj
