-- Prove2me | solution 1 for GlobalTheory.EtC.Gysin.gysinHl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:26:03.889898+00:00
-- url     : https://prove2.me/submissions/c034fa28-3885-4b7b-9731-67fe6d6d8024

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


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
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.EtC.Gysin
theorem _root_.solution {Z X : Scheme.{0}} (f : Z ⟶ X) (dZ dX : ℕ) (b i : ℤ)
    (h : ∃ g : Hl l (sch.obj Z) b i →ₗ[ℤ_[l]] Hl l (sch.obj X) (b + 2 * ((dX : ℤ) - dZ)) (i + ((dX : ℤ) - dZ)),
      ∀ (x : Hl l (sch.obj Z) b i) (k : ℕ), (g x).1 k = gysin (l ^ k) f dZ dX b i (x.1 k))
    (x : Hl l (sch.obj Z) b i) (k : ℕ) : (gysinHl l f dZ dX b i x).1 k = gysin (l ^ k) f dZ dX b i (x.1 k) :=
  pick_spec h x k
end GlobalTheory.EtC.Gysin
