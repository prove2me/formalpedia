-- Prove2me | solution 1 for Erdos274.le_mul_totient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:02.745223+00:00
-- url     : https://prove2.me/submissions/4dbd79ca-fead-4681-9d09-538eed759659

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.mass_empty
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_singleton

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution :
    ∀ {d : ℕ}, 0 < d → ∀ {M : ℕ}, 1 ≤ M →
      (∀ q ∈ d.primeFactors, q ≤ M) → d ≤ M * d.totient := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd M hM hfac
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with h1 | h1
    · simpa [← h1] using hM
    -- `d ≥ 2`: split off the largest prime factor `q`.
    obtain ⟨q, hq_mem, hq_max⟩ :=
      Finset.exists_max_image d.primeFactors id
        ⟨d.minFac, Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega), d.minFac_dvd, hd.ne'⟩⟩
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq_mem
    set e := d.factorization q with he
    set d' := d / q ^ e with hd'
    have hsplit : q ^ e * d' = d := Nat.ordProj_mul_ordCompl_eq_self d q
    have hd'pos : 0 < d' := Nat.ordCompl_pos q hd.ne'
    have hqe : 0 < e := hq.factorization_pos_of_dvd hd.ne' hqd
    have hd'lt : d' < d :=
      Nat.div_lt_self hd (Nat.one_lt_pow hqe.ne' hq.one_lt)
    -- Prime factors of `d'` are `< q`, hence `≤ q - 1`.
    have hfac' : ∀ r ∈ d'.primeFactors, r ≤ q - 1 := by
      intro r hr
      obtain ⟨hrp, hrd', -⟩ := Nat.mem_primeFactors.mp hr
      have hd'd : d' ∣ d := Nat.ordCompl_dvd d q
      have hrd : r ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hrp, hrd'.trans hd'd, hd.ne'⟩
      have hrq : r ≠ q := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hq hd.ne' hrd'
      have := hq_max r hrd
      simp only [id] at this
      omega
    have hIH : d' ≤ (q - 1) * d'.totient :=
      ih d' hd'lt hd'pos (by have := hq.two_le; omega) hfac'
    -- Assemble: `d = q^e * d' ≤ q^e * (q-1) * φ(d') = q * φ(d) ≤ M * φ(d)`.
    have htot : d.totient = q ^ (e - 1) * (q - 1) * d'.totient := by
      rw [← hsplit, Nat.totient_mul
        (Nat.Coprime.pow_left e (Nat.coprime_ordCompl hq hd.ne')),
        Nat.totient_prime_pow hq hqe]
    calc d = q ^ e * d' := hsplit.symm
      _ ≤ q ^ e * ((q - 1) * d'.totient) := Nat.mul_le_mul_left _ hIH
      _ = q * (q ^ (e - 1) * (q - 1) * d'.totient) := by
          rw [show q ^ e = q * q ^ (e - 1) from by
            rw [← pow_succ', Nat.sub_add_cancel hqe]]
          ring
      _ = q * d.totient := by rw [htot]
      _ ≤ M * d.totient := Nat.mul_le_mul_right _ (hfac q hq_mem)
end Erdos274
