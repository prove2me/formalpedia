-- Prove2me | solution 1 for GlobalTheory.PlaceProj.hom_eq_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:01.070458+00:00
-- url     : https://prove2.me/submissions/9c9222c5-75b7-4645-bef6-67b84d9c8879

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_b3.hex_28.Thm_GlobalTheory_PlaceProj_card_hom_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
namespace GlobalTheory.PlaceProj
theorem _root_.solution {O k ι : Type} [CommRing O] [CommRing k] [IsDomain k] [Finite ι] (l : ℕ) (hl : l.Prime)
    [CharP k l] (e : ι → O →+* k) (he : Function.Injective e) (i0 : ι)
    (hq : ∀ x, e i0 x ^ l ^ Nat.card ι = e i0 x) (hk : ∀ i x, e i0 x = 0 → e i x = 0)
    (ψ : O →+* k) (hψ : ∀ x, e i0 x = 0 → ψ x = 0) : ∃ i, ψ = e i := by
  classical
  by_contra hne
  push_neg at hne
  haveI : Nonempty ι := ⟨i0⟩
  let f : Option ι → O →+* k := fun o => o.elim ψ e
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd h (hne b)
    · exact absurd h.symm (hne a)
    · exact congrArg some (he h)
  have hfk : ∀ o, ∀ x ∈ RingHom.ker (e i0), f o x = 0 := by
    rintro (_ | a) x hx
    · exact hψ x hx
    · exact hk a x hx
  have := card_hom_le l (Nat.card ι) hl Nat.card_pos.ne' (RingHom.kerLift (e i0)) (RingHom.kerLift_injective _)
    (fun m => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [RingHom.kerLift_mk, hq])
    (fun o => Ideal.Quotient.lift _ (f o) (hfk o)) (fun a b h => hf (by
      ext x
      exact RingHom.congr_fun h (Ideal.Quotient.mk _ x)))
  rw [Finite.card_option] at this
  omega
end GlobalTheory.PlaceProj
