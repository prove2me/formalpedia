-- Prove2me | solution 1 for Kloosterman.totient_mul_norm_pow_four_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:19:48.82811+00:00
-- url     : https://prove2.me/submissions/80d4158b-14b1-4eb3-912b-414df27097b9

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments
import Theorems.hex_5f.hex_db.Thm_Kloosterman_sum_norm_sq_addChar

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `K(a u, b) = K(a, b u)` for a unit `u`. -/
theorem kloosterman_mul_unit (a b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (a * (u : ZMod q)) b = kloosterman a (b * (u : ZMod q)) := by
  unfold kloosterman
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  have h : (u : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := u.mul_inv
  congr 1
  simp only [Equiv.coe_mulLeft, Units.val_mul, mul_inv_rev]
  linear_combination (-(b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))) * h

/-- `K(a u, b u⁻¹) = K(a, b)` for a unit `u`. -/
theorem kloosterman_mul_unit_inv (a b : ZMod q) (u : (ZMod q)ˣ) :
    kloosterman (a * (u : ZMod q)) (b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = kloosterman a b := by
  rw [kloosterman_mul_unit, mul_assoc, Units.inv_mul, mul_one]

end Kloosterman
end

section
open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `K(a, b)² = ∑_{x, y} e((a (x + y) + b (x⁻¹ + y⁻¹))/q)`. -/
theorem kloosterman_sq (a b : ZMod q) :
    kloosterman a b ^ 2 = ∑ s : (ZMod q)ˣ × (ZMod q)ˣ,
      ZMod.stdAddChar (a * ((s.1 : ZMod q) + (s.2 : ZMod q)) +
        b * (((s.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((s.2⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
  rw [sq, kloosterman, sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The fourth moment: `∑_{a, b mod q} |K(a, b; q)|⁴ = q² N(q)`. -/
theorem sum_norm_pow_four_kloosterman :
    ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 4 = (q : ℝ) ^ 2 * fourCount q := by
  have h := sum_norm_sq_addChar (q := q)
    (fun s : (ZMod q)ˣ × (ZMod q)ˣ ↦ (s.1 : ZMod q) + (s.2 : ZMod q))
    (fun s : (ZMod q)ˣ × (ZMod q)ˣ ↦
      ((s.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((s.2⁻¹ : (ZMod q)ˣ) : ZMod q))
  rw [fourCount, ← h]
  refine sum_congr rfl fun ab _ ↦ ?_
  rw [← kloosterman_sq, norm_pow, ← pow_mul]

section prime

variable {p : ℕ} [Fact p.Prime]

end prime

end Kloosterman
end

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
theorem solution (a : (ZMod q)ˣ) (b : ZMod q) :
    (q.totient : ℝ) * ‖kloosterman (a : ZMod q) b‖ ^ 4 ≤ (q : ℝ) ^ 2 * fourCount q := by
  classical
  rw [← sum_norm_pow_four_kloosterman]
  set f : (ZMod q)ˣ → ZMod q × ZMod q :=
    fun u ↦ ((a : ZMod q) * u, b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) with hf
  have hinj : Function.Injective f := by
    intro u v huv
    have h1 : ((a * u : (ZMod q)ˣ) : ZMod q) = ((a * v : (ZMod q)ˣ) : ZMod q) := by
      simpa [hf] using congrArg Prod.fst huv
    exact mul_left_cancel (Units.ext h1)
  calc (q.totient : ℝ) * ‖kloosterman (a : ZMod q) b‖ ^ 4
      = ∑ u : (ZMod q)ˣ, ‖kloosterman (f u).1 (f u).2‖ ^ 4 := by
        simp only [hf, kloosterman_mul_unit_inv, sum_const, card_univ,
          ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ = ∑ ab ∈ univ.image f, ‖kloosterman ab.1 ab.2‖ ^ 4 := by
        rw [sum_image fun u _ v _ h ↦ hinj h]
    _ ≤ ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
