-- Prove2me | solution 1 for OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:55:38.065067+00:00
-- url     : https://prove2.me/submissions/b14f5560-fb36-4e68-817c-916312ff5cb1

import Theorems.hex_82.hex_1f.Thm_ArtinPrimitiveRoots_siegel_walfisz
import Definitions.hex_71.hex_53.Def_OAIQ556U000

namespace OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

open ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

/-- OpenAI's prime count in a progression is the Artin development's, at the residue `r % q`. -/
theorem card_intervalPrimes_eq_primeCountingAP {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 0 < q) (r : ℤ) :
    (intervalPrimes 0 X q r).card =
      ArtinPrimitiveRoots.primeCountingAP X q (r % (q : ℤ)).toNat := by
  classical
  unfold ArtinPrimitiveRoots.primeCountingAP intervalPrimes
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, zero_add, max_eq_left hX]
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hnn : 0 ≤ r % (q : ℤ) := Int.emod_nonneg r hq'.ne'
  have hlt : r % (q : ℤ) < q := Int.emod_lt_of_pos r hq'
  have hv : (((r % (q : ℤ)).toNat : ℕ) : ℤ) = r % q := Int.toNat_of_nonneg hnn
  have hmod : (Int.ModEq (q : ℤ) (p : ℤ) r) ↔ p ≡ (r % (q : ℤ)).toNat [MOD q] := by
    rw [← Int.natCast_modEq_iff, hv]
    unfold Int.ModEq
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  constructor
  · rintro ⟨hlt, hp, _, _, hm⟩
    exact ⟨hlt, hp, hmod.mp hm⟩
  · rintro ⟨hlt, hp, hm⟩
    have hpX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX).mp (Nat.lt_succ_iff.mp hlt)
    exact ⟨hlt, hp, by exact_mod_cast hp.pos, hpX, hmod.mpr hm⟩

theorem logarithmicIntegral_eq_logIntegral (X : ℝ) :
    logarithmicIntegral X = ArtinPrimitiveRoots.logIntegral X := rfl

theorem coprime_toNat_emod {q : ℕ} (hq : 0 < q) {r : ℤ} (hr : IsCoprime r (q : ℤ)) :
    Nat.Coprime (r % (q : ℤ)).toNat q := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hv : (((r % (q : ℤ)).toNat : ℕ) : ℤ) = r % q := Int.toNat_of_nonneg (Int.emod_nonneg r hq'.ne')
  rw [← Nat.isCoprime_iff_coprime, hv]
  -- r % q = r - q * (r / q)
  have : r % (q : ℤ) = r + (q : ℤ) * (-(r / q)) := by rw [Int.emod_def]; ring
  rw [this]
  exact hr.add_mul_left_left _

theorem siegel_walfisz_dev (A M : ℝ) (hA : 0 < A) (hM : 0 < M) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ (Real.log X)^A →
      |((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ)| ≤
        C*X/(Real.log X)^M := by
  obtain ⟨C, hC⟩ := ArtinPrimitiveRoots.siegel_walfisz M A hM hA
  refine ⟨max C 1, 3, lt_of_lt_of_le one_pos (le_max_right _ _), le_rfl, ?_⟩
  intro X hX q r hq hr hqX
  have hX0 : 0 ≤ X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have h := hC X (by linarith) q hq (by simpa using hqX) _ (coprime_toNat_emod hq hr)
  rw [card_intervalPrimes_eq_primeCountingAP hX0 hq r, logarithmicIntegral_eq_logIntegral]
  refine h.trans ?_
  rw [Real.rpow_neg hlog.le, mul_div_assoc, ← div_eq_mul_inv]
  have : 0 ≤ X / Real.log X ^ M := div_nonneg hX0 (Real.rpow_nonneg hlog.le _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

end OAI.Erdos970.Erdos970Dependency.SiegelWalfisz

theorem solution : type_of% @OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz_dev :=
  @OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz_dev
