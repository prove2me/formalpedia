-- Prove2me | solution 1 for UpperTheory.V.Odd.selCard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:39:09.121339+00:00
-- url     : https://prove2.me/submissions/dea6944b-d5a4-41a4-a243-1c347d3193bc

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_08.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardSel
import Definitions.hex_ed.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CardSUnit
import Definitions.hex_51.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_CardAbove
import Definitions.hex_07.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_SelCard
import Theorems.hex_4b.hex_09.Thm_UpperTheory_V_Kum_cardSUnit
import Theorems.hex_95.hex_25.Thm_UpperTheory_V_Kum_cardSel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
private theorem above_card (F : Type) [Field F] [NumberField F] (l : ℕ) [hl : Fact l.Prime] :
    (Above F l).Finite ∧ Nat.card (Above F l) ≤ Module.finrank ℚ F := by
  classical
  have hn : l.Prime := hl.out
  have hp0 : (Ideal.span {(l : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne_zero
  have hmax : (Ideal.span {(l : ℤ)} : Ideal ℤ).IsMaximal := inferInstance
  have hm : ∀ p : Above F l, p.1.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := by
    rintro ⟨p, hp⟩
    have hp' : ((l : ℕ) : 𝓞 F) ∈ p.asIdeal := hp
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    have := p.isPrime
    refine ⟨p.isPrime, ⟨hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_⟩⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact hp'
  let f : Above F l → IsDedekindDomain.primesOverFinset (Ideal.span {(l : ℤ)}) (𝓞 F) := fun p => ⟨_, hm p⟩
  have hf : Function.Injective f := fun p q h =>
    Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Ideal.card_primesOverFinset_le_finrank (𝓞 F) ℚ F hp0
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] (l : ℕ) [Fact l.Prime], Finite (SelK (Above E l) l ⧸ (powK E l).subgroupOf (SelK (Above E l) l)) ∧ Nat.card (SelK (Above E l) l ⧸ (powK E l).subgroupOf (SelK (Above E l) l)) ≤ l ^ (2 * Module.finrank ℚ E) * classNumber E := by
  intro E _ _ l hl
  have hn : l.Prime := hl.out
  haveI : NeZero l := ⟨hn.ne_zero⟩
  obtain ⟨hfin, hcard⟩ := above_card E l
  have h := cardSel E (Above E l) l hn.ne_zero
  rw [cardSUnit E (Above E l) l hfin] at h
  have hsurj : Function.Surjective (QuotientGroup.mk : ClassGroup (𝓞 E) → ClS (Above E l)) :=
    QuotientGroup.mk_surjective
  haveI : Finite (ClS (Above E l)) := Finite.of_surjective _ hsurj
  haveI : Nonempty {c : ClS (Above E l) // c ^ l = 1} := ⟨⟨1, one_pow _⟩⟩
  have h1 : Nat.card {c : ClS (Above E l) // c ^ l = 1} ≤ classNumber E := by
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    refine (Nat.card_le_card_of_surjective _ hsurj).trans ?_
    rw [classNumber, Nat.card_eq_fintype_card]
  have h2 : Nat.card (rootsOfUnity l E) ≤ l := card_rootsOfUnity E l
  have h3 := InfinitePlace.card_add_two_mul_card_eq_rank E
  have h4 : 0 < Module.finrank ℚ E := Module.finrank_pos
  refine ⟨Nat.finite_of_card_ne_zero ?_, ?_⟩
  · rw [h]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn.ne_zero) Nat.card_pos.ne') Nat.card_pos.ne'
  · rw [h]
    refine Nat.mul_le_mul ?_ h1
    refine (Nat.mul_le_mul_left _ h2).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hn.pos (by omega)
end UpperTheory.V.Odd
