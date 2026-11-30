-- Prove2me | solution 1 for UpperTheory.V.ZK.Ct.pow_eq_one_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:41.117237+00:00
-- url     : https://prove2.me/submissions/a8e35add-3c7c-4c1c-ba82-e5b3f506150f

import Definitions.hex_1e.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TorsionExponentBound
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Definitions.hex_e7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_TwoLe
import Definitions.hex_a0.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_SelmerOrderCounts_PowEqOneOfDvd
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Ct
section
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {l c ν : ℕ} {ζ : (𝓞 F)ˣ}
  {γ : F ≃ₐ[L] F}
private theorem pow_sub_dvd_of_pow_dvd_one_add_pow_pow_sub_one (l c ν j : ℕ) (hl : l.Prime) (h1 : 1 ≤ c) (h2 : l = 2 → 2 ≤ c)
    (hcν : c ≤ ν) (hj : l ^ ν ∣ (1 + l ^ c) ^ j - 1) : l ^ (ν - c) ∣ j := by
  have hpl : Prime l := hl.prime
  have hndvd : ¬ l ∣ 1 + l ^ c := fun h =>
    hl.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_left (dvd_pow_self l (by omega))).mp h))
  have key : emultiplicity l ((1 + l ^ c) ^ j - 1) = c + emultiplicity l j := by
    rcases hl.eq_two_or_odd' with rfl | hodd
    · have hc2 := h2 rfl
      have hle : 1 ≤ (1 + 2 ^ c) ^ j := Nat.one_le_pow _ _ (by positivity)
      have := Int.two_pow_sub_pow' (x := 1 + 2 ^ c) (y := 1) j ?_ ?_
      · rw [one_pow, add_sub_cancel_left] at this
        rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity, Nat.cast_sub hle]
        push_cast
        rw [this, emultiplicity_pow_self_of_prime Int.prime_two]
      · rw [add_sub_cancel_left]
        exact (pow_dvd_pow 2 hc2 : (2:ℤ) ^ 2 ∣ 2 ^ c)
      · intro h
        apply hndvd
        exact_mod_cast h
    · have := Nat.emultiplicity_pow_sub_pow hl hodd (x := 1 + l ^ c) (y := 1)
        (by rw [Nat.add_sub_cancel_left]; exact dvd_pow_self l (by omega)) hndvd j
      rw [one_pow, Nat.add_sub_cancel_left, emultiplicity_pow_self_of_prime hpl] at this
      exact this
  have hν := (pow_dvd_iff_le_emultiplicity.mp hj)
  rw [key] at hν
  apply pow_dvd_iff_le_emultiplicity.mpr
  have e : ((ν : ℕ) : ℕ∞) = (c : ℕ∞) + ((ν - c : ℕ) : ℕ∞) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hcν]
  rw [e] at hν
  exact (WithTop.add_le_add_iff_left (ENat.coe_ne_top c)).mp hν
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Ct
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {l c ν : ℕ} {ζ : (𝓞 F)ˣ}
  {γ : F ≃ₐ[L] F}
namespace UpperTheory.V.ZK.Ct
theorem _root_.solution (hl : l.Prime) (h : Lay l c ν ζ γ) (j : ℕ)
    (hj : l ^ ν ∣ (1 + l ^ c) ^ j - 1) : γ ^ j = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, h.ord]
  exact pow_sub_dvd_of_pow_dvd_one_add_pow_pow_sub_one l c ν j hl h.c_pos h.c_two h.c_le hj
end UpperTheory.V.ZK.Ct
