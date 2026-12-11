-- Prove2me | solution 1 for HaoNing2026.dkss_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:00:29.968244+00:00
-- url     : https://prove2.me/submissions/17b0aa53-a733-47cd-ae14-d04e6e5e5f20

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

open HaoNing2026

theorem solution {Z : Type*} [AddCommGroup Z] [Fintype Z] [Nontrivial Z] (k : ℕ)
    (hk2 : k ≤ 2) (hk : k < leastPrimeDivisor Z) (a : Fin k → Z) (ha : Function.Injective a)
    (b : Fin k → Z) : HasDistinctSums a b := by
  have inj2 : ∀ f : Fin 2 → Z, f 0 ≠ f 1 → Function.Injective f := by
    intro f h i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl
  interval_cases k
  · exact ⟨1, fun i => i.elim0⟩
  · exact ⟨1, fun i j _ => Subsingleton.elim i j⟩
  · by_cases h1 : a 0 + b 0 = a 1 + b 1
    · by_cases h2 : a 0 + b 1 = a 1 + b 0
      · exfalso
        have hx : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr (ha.ne (by decide))
        have h2x : 2 • (a 0 - a 1) = 0 := by
          rw [two_nsmul]
          calc (a 0 - a 1) + (a 0 - a 1)
              = (a 0 + b 0 - (a 1 + b 1)) + (a 0 + b 1 - (a 1 + b 0)) := by abel
            _ = 0 := by rw [h1, h2, sub_self, sub_self, add_zero]
        have hd : addOrderOf (a 0 - a 1) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2x
        have hne1 : addOrderOf (a 0 - a 1) ≠ 1 := fun h =>
          hx (AddMonoid.addOrderOf_eq_one_iff.mp h)
        have h2' : addOrderOf (a 0 - a 1) = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hne1
        have hcard : 2 ∣ Fintype.card Z := h2' ▸ addOrderOf_dvd_card
        have hle : (Fintype.card Z).minFac ≤ 2 := Nat.minFac_le_of_dvd (le_refl 2) hcard
        unfold leastPrimeDivisor at hk
        omega
      · refine ⟨Equiv.swap 0 1, inj2 _ ?_⟩
        simpa using h2
    · refine ⟨1, inj2 _ ?_⟩
      simpa using h1
