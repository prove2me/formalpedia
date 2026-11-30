-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.apply_eq_of_pow_eq_one_of_forall_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:42:12.493073+00:00
-- url     : https://prove2.me/submissions/a13aa743-0ff8-431b-9569-31fad6096bfd

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution {L : Type*} [Field L] [CharZero L] (σ : L ≃ₐ[ℚ] L)
    (hσ : ∀ p k : ℕ, p.Prime → ∀ ζ : L, ζ ^ (p ^ k) = 1 → σ ζ = ζ) {n : ℕ} (hn : n ≠ 0) {ζ : L}
    (hζ : ζ ^ n = 1) : σ ζ = ζ := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing ζ with
  | prime_pow p k hp _ => exact hσ p k hp ζ hζ
  | zero => exact absurd rfl hn
  | one => rw [pow_one] at hζ; rw [hζ, map_one]
  | coprime a b ha hb hab iha ihb =>
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hζ
      exact zero_ne_one hζ
    have hA : σ (ζ ^ a) = ζ ^ a :=
      ihb (by omega) (by rw [← pow_mul, hζ])
    have hB : σ (ζ ^ b) = ζ ^ b :=
      iha (by omega) (by rw [← pow_mul, mul_comm b a, hζ])
    have e : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
      rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one]
    have hz : ζ = (ζ ^ a) ^ Nat.gcdA a b * (ζ ^ b) ^ Nat.gcdB a b := by
      rw [← zpow_natCast, ← zpow_natCast ζ b, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hζ0, ← e,
        zpow_one]
    rw [hz, map_mul, map_zpow₀, map_zpow₀, hA, hB]
end GroundTheory.Global.RationalSymbol
