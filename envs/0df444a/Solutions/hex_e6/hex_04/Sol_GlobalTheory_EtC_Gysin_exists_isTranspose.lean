-- Prove2me | solution 1 for GlobalTheory.EtC.Gysin.exists_isTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:28:33.753782+00:00
-- url     : https://prove2.me/submissions/81492ab7-7d83-4d02-9c8c-c2fb8a1fba95

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
import Theorems.hex_97.hex_73.Thm_GlobalTheory_EtC_Gysin_form_add
import Theorems.hex_e7.hex_13.Thm_GlobalTheory_EtC_Gysin_pairing_add
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_EtC_Gysin_pairing_iff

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
theorem _root_.solution (hX : IsPerfect q dX tX) : ∃ γ, IsTranspose q f dZ dX tZ tX b i γ := by
  choose c hc hu using fun a => hX _ _ (form f dZ dX tZ b i a)
  refine ⟨AddMonoidHom.mk' c fun a a' => ?_, fun a y => ((pairing_iff a (c a)).1 (hc a)) y⟩
  refine (hu (a + a') _ fun y => ?_).symm
  rw [form_add, AddMonoidHom.add_apply, hc a y, hc a' y, pairing_add]
end GlobalTheory.EtC.Gysin
