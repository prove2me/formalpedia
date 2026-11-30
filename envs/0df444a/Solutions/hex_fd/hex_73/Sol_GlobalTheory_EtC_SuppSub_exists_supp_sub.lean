-- Prove2me | solution 1 for GlobalTheory.EtC.SuppSub.exists_supp_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:24:01.542125+00:00
-- url     : https://prove2.me/submissions/bfe84676-34b3-418f-b954-e849448563e2

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSuppSub
import Theorems.hex_26.hex_4e.Thm_GlobalTheory_EtC_SuppSub_loc_iff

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SuppSub
variable {R : Type} [CommRing R] (Z : Scheme.{0} → Prop) (hZ : ∀ (V U : Scheme.{0}) (_ : V ⟶ U), Z U → Z V)
namespace GlobalTheory.EtC.SuppSub
theorem _root_.solution : ∀ (R : Type) [CommRing R] (C : Cx R) (Z : Scheme.{0} → Prop), (∀ (V U : Scheme.{0}) (_ : V ⟶ U), Z U → Z V) → ∃ (D : Cx R) (ι : D ⟶ C), (∀ n U, Function.Injective (Sec.map (ι.f n) (U := U))) ∧ ∀ n U (a : Sec (C.X n) U), (∃ b, Sec.map (ι.f n) b = a) ↔ Loc U fun V g => Z V ∨ Sec.res g a = 0 := by
  intro R _ C Z hZ
  refine ⟨suppCx Z hZ C, suppCxι Z hZ C, fun n U => ?_, fun n U a => ?_⟩
  · intro b b' h
    exact Subtype.ext (p := fun x => x ∈ supp Z hZ (C.X n) U) h
  · rw [loc_iff Z hZ]
    constructor
    · rintro ⟨b, rfl⟩
      exact (show ↥(supp Z hZ (C.X n) U) from b).2
    · intro h
      exact ⟨(⟨a, h⟩ : ↥(supp Z hZ (C.X n) U)), rfl⟩
end GlobalTheory.EtC.SuppSub
