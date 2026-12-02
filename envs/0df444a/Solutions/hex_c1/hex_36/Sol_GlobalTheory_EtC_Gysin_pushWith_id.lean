-- Prove2me | solution 1 for GlobalTheory.EtC.Gysin.pushWith_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:39.117155+00:00
-- url     : https://prove2.me/submissions/0a405477-d862-4cb0-84d2-12a106967bde

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
import Theorems.hex_e5.hex_05.Thm_GlobalTheory_EtC_Gysin_Ht_cast_cast
import Theorems.hex_21.hex_76.Thm_GlobalTheory_EtC_Gysin_cup_cast_left
import Theorems.hex_56.hex_22.Thm_GlobalTheory_EtC_Gysin_Ht_castHom_apply
import Theorems.hex_fe.hex_ec.Thm_GlobalTheory_EtC_Gysin_pushWith_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Gysin
open GlobalTheory.EtC
variable {q : ℕ}
variable {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (tZ : Ht q (sch.obj Z) (2 * dZ) dZ →+ ZMod q)
  (tX : Ht q (sch.obj X) (2 * dX) dX →+ ZMod q) (b i : ℤ)
variable {f dZ dX tZ tX b i}
namespace GlobalTheory.EtC.Gysin
theorem _root_.solution {d : ℕ} {t : Ht q (sch.obj X) (2 * d) d →+ ZMod q} (ht : IsPerfect q d t) :
    pushWith q (𝟙 X) d d t t b i = Ht.castHom (by ring) (by ring) := by
  rw [pushWith_eq_iff ht]
  intro a y
  rw [CategoryTheory.Functor.map_id, pull_id, Ht.castHom_apply, cup_cast_left, Ht.cast_cast]
end GlobalTheory.EtC.Gysin
