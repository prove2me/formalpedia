-- Prove2me | solution 1 for AHU.FFT.theorem_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T15:46:08.272553+00:00
-- url     : https://prove2.me/submissions/6300088a-de32-4f82-9b00-138445f92986

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT
import Definitions.hex_4f.hex_2c.Def_AHU_FFT_Convolution

set_option autoImplicit false

namespace AHU.FFT

variable {R : Type*} [CommRing R] {n : ℕ} {ω : R}

theorem entry_natCast (a : Fin n → R) (k : ℕ) (hk : k < n) :
    entry a (k : ℤ) = a ⟨k, hk⟩ := by
  unfold entry
  rw [dif_pos ⟨Int.natCast_nonneg k, by exact_mod_cast hk⟩]
  congr 1

theorem orth_sum (hωn : ω ^ n = 1)
    (hsum : ∀ p : ℕ, 1 ≤ p → p < n → ∑ j ∈ Finset.range n, ω ^ (j * p) = 0)
    (hn1 : 1 ≤ n) (e : ℕ) :
    ∑ s ∈ Finset.range n, ω ^ (s * e) = if e % n = 0 then (n : R) else 0 := by
  by_cases he : e % n = 0
  · rw [if_pos he]
    obtain ⟨q, hq⟩ : n ∣ e := Nat.dvd_of_mod_eq_zero he
    have hterm : ∀ s : ℕ, ω ^ (s * e) = 1 := by
      intro s
      rw [hq]
      have hexp : s * (n * q) = n * (s * q) := by ring
      rw [hexp, pow_mul, hωn, one_pow]
    simp [hterm]
  · rw [if_neg he]
    set p := e % n with hp
    have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr he
    have hpn : p < n := Nat.mod_lt _ (by omega)
    have hdecomp : e = p + n * (e / n) := (Nat.mod_add_div e n).symm
    have hterm : ∀ s : ℕ, ω ^ (s * e) = ω ^ (s * p) := by
      intro s
      have hexp : s * e = s * p + n * (s * (e / n)) := by
        conv_lhs => rw [hdecomp]
        ring
      rw [hexp, pow_add]
      have h1 : ω ^ (n * (s * (e / n))) = 1 := by rw [pow_mul, hωn, one_pow]
      rw [h1, mul_one]
    rw [Finset.sum_congr rfl (fun s _ => hterm s)]
    exact hsum p hp1 hpn

theorem collapse (hωn : ω ^ n = 1)
    (hsum : ∀ p : ℕ, 1 ≤ p → p < n → ∑ j ∈ Finset.range n, ω ^ (j * p) = 0)
    (hn1 : 1 ≤ n) (hn : IsUnit (n : R))
    (hηpow : ∀ m : ℕ, (Ring.inverse ω) ^ m = ω ^ ((n - 1) * m))
    (α β : ℕ → R) (a b : Fin n → R) (i : Fin n) :
    idft ω (dft ω (fun j => α (j : ℕ) * a j) * dft ω (fun k => β (k : ℕ) * b k)) i
      = ∑ j : Fin n, ∑ k : Fin n, (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
          (if ((j : ℕ) + (k : ℕ)) % n = (i : ℕ) then (1 : R) else 0) := by
  have hnm1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
    have hh : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
      have h2 : ((n - 1 : ℕ) : ZMod n) + (1 : ZMod n) = (((n - 1) + 1 : ℕ) : ZMod n) := by
        push_cast; ring
      rw [h2, Nat.sub_add_cancel hn1, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hh
  have hcond : ∀ j k : Fin n,
      (((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)) % n = 0) ↔ (((j : ℕ) + (k : ℕ)) % n = (i : ℕ)) := by
    intro j k
    have hz : ((((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)) : ℕ) : ZMod n)
        = ((j : ℕ) : ZMod n) + ((k : ℕ) : ZMod n) - ((i : ℕ) : ZMod n) := by
      push_cast
      rw [hnm1]
      ring
    constructor
    · intro h
      have h1 : ((((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)) : ℕ) : ZMod n) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero h
      rw [hz] at h1
      have h2 : ((j : ℕ) : ZMod n) + ((k : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) :=
        sub_eq_zero.mp h1
      have h3 : ((((j : ℕ) + (k : ℕ)) : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) := by
        push_cast; exact h2
      have hmodeq : (j : ℕ) + (k : ℕ) ≡ (i : ℕ) [MOD n] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp h3
      have hmodi : ((j : ℕ) + (k : ℕ)) % n = ((i : ℕ)) % n := hmodeq
      rwa [Nat.mod_eq_of_lt i.isLt] at hmodi
    · intro h
      have hmodeq : (j : ℕ) + (k : ℕ) ≡ (i : ℕ) [MOD n] := by
        have hh : ((j : ℕ) + (k : ℕ)) % n = ((i : ℕ)) % n := by
          rw [h, Nat.mod_eq_of_lt i.isLt]
        exact hh
      have h3 : ((((j : ℕ) + (k : ℕ)) : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodeq
      have h2 : ((j : ℕ) : ZMod n) + ((k : ℕ) : ZMod n) - ((i : ℕ) : ZMod n) = 0 := by
        have hh : ((j : ℕ) : ZMod n) + ((k : ℕ) : ZMod n) = ((i : ℕ) : ZMod n) := by
          push_cast at h3 ⊢; exact h3
        rw [hh]; simp
      rw [← hz] at h2
      have hdvd : n ∣ (j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ) :=
        (ZMod.natCast_eq_zero_iff _ n).mp h2
      exact Nat.mod_eq_zero_of_dvd hdvd
  have hexp : ∀ s j k : Fin n,
      ((α (j : ℕ) * a j) * ω ^ ((s : ℕ) * (j : ℕ)) *
        ((β (k : ℕ) * b k) * ω ^ ((s : ℕ) * (k : ℕ)))) * (Ring.inverse ω) ^ ((i : ℕ) * (s : ℕ))
      = (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
          ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ))) := by
    intro s j k
    rw [hηpow]
    have hexp2 : (s : ℕ) * (j : ℕ) + ((s : ℕ) * (k : ℕ) + (n - 1) * ((i : ℕ) * (s : ℕ)))
        = (s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)) := by ring
    calc (α (j : ℕ) * a j) * ω ^ ((s : ℕ) * (j : ℕ)) *
          ((β (k : ℕ) * b k) * ω ^ ((s : ℕ) * (k : ℕ))) * ω ^ ((n - 1) * ((i : ℕ) * (s : ℕ)))
        = (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
            (ω ^ ((s : ℕ) * (j : ℕ)) * (ω ^ ((s : ℕ) * (k : ℕ)) * ω ^ ((n - 1) * ((i : ℕ) * (s : ℕ))))) := by ring
      _ = (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
            ω ^ ((s : ℕ) * (j : ℕ) + ((s : ℕ) * (k : ℕ) + (n - 1) * ((i : ℕ) * (s : ℕ)))) := by
          rw [← pow_add, ← pow_add]
      _ = (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
            ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ))) := by rw [hexp2]
  have hinner : ∀ j k : Fin n,
      Ring.inverse (n : R) * ∑ s : Fin n,
        ((α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
          ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ))))
      = (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
          (if ((j : ℕ) + (k : ℕ)) % n = (i : ℕ) then (1 : R) else 0) := by
    intro j k
    -- ∑ s, C * ω^(s*e) = C * ∑ s, ω^(s*e)  (Fin sum), then convert to range
    have hfact : (∑ s : Fin n, (α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
          ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ))))
        = ((α (j : ℕ) * a j) * (β (k : ℕ) * b k)) *
          (∑ s : Fin n, ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)))) := by
      rw [Finset.mul_sum]
    rw [hfact]
    have hrange : (∑ s : Fin n, ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ))))
        = ∑ s ∈ Finset.range n, ω ^ (s * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ))) := by
      exact Fin.sum_univ_eq_sum_range (fun s => ω ^ (s * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)))) n
    rw [hrange, orth_sum hωn hsum hn1]
    by_cases hc : ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)) % n = 0
    · rw [if_pos hc, if_pos ((hcond j k).mp hc)]
      calc Ring.inverse (n : R) * (((α (j : ℕ) * a j) * (β (k : ℕ) * b k)) * (n : R))
          = ((α (j : ℕ) * a j) * (β (k : ℕ) * b k)) * (Ring.inverse (n : R) * (n : R)) := by ring
        _ = ((α (j : ℕ) * a j) * (β (k : ℕ) * b k)) * 1 := by
            rw [Ring.inverse_mul_cancel (n : R) hn]
        _ = (α (j : ℕ) * a j) * (β (k : ℕ) * b k) * 1 := by ring
    · rw [if_neg hc, if_neg (fun h => hc ((hcond j k).mpr h))]
      simp
  -- main calc
  show Ring.inverse (n : R) * ∑ s : Fin n,
      (dft ω (fun j => α (j : ℕ) * a j) s * dft ω (fun k => β (k : ℕ) * b k) s) *
        (Ring.inverse ω) ^ ((i : ℕ) * (s : ℕ)) = _
  rw [Finset.mul_sum]
  have hterm : ∀ s : Fin n,
      Ring.inverse (n : R) *
        ((dft ω (fun j => α (j : ℕ) * a j) s * dft ω (fun k => β (k : ℕ) * b k) s) *
          (Ring.inverse ω) ^ ((i : ℕ) * (s : ℕ)))
      = ∑ j : Fin n, ∑ k : Fin n, Ring.inverse (n : R) *
          ((α (j : ℕ) * a j) * (β (k : ℕ) * b k) *
            ω ^ ((s : ℕ) * ((j : ℕ) + (k : ℕ) + (n - 1) * (i : ℕ)))) := by
    intro s
    unfold dft
    simp only []
    rw [Finset.sum_mul_sum]
    -- goal shape: inv * (∑ j ∑ k,((αj aj * ω^(s*j)) * (βk bk * ω^(s*k))) * invω^(i*s)) = ∑ j ∑k inv*(...)
    rw [Finset.sum_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hexp s j k]
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  -- swap: ∑ s ∑ j ∑ k F = ∑ j ∑ k ∑ s F
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  exact hinner j k

/-- If `n` is even (and `n ≥ 1`), a square root `ψ` of a principal root `ω` satisfies `ψ^n = -1`. -/
theorem psi_pow_eq_neg_one {R : Type*} [CommRing R] {n : ℕ} {ω ψ : R}
    (hωn : ω ^ n = 1)
    (hsum : ∀ p : ℕ, 1 ≤ p → p < n → ∑ j ∈ Finset.range n, ω ^ (j * p) = 0)
    (hn1 : 1 ≤ n) (hn : IsUnit (n : R)) (hψ : ψ ^ 2 = ω) (hEv : Even n) :
    ψ ^ n = -1 := by
  obtain ⟨m, hm⟩ := hEv
  have hm1 : 1 ≤ m := by omega
  have hmn : n = 2 * m := by omega
  set ζ : R := ω ^ m with hζdef
  have hζ2 : ζ ^ 2 = 1 := by
    rw [hζdef, ← pow_mul]
    have e : m * 2 = n := by omega
    rw [e, hωn]
  have hpsum : ∑ j ∈ Finset.range n, ω ^ (j * m) = 0 := hsum m hm1 (by omega)
  have hsumζ0 : ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
    rw [Finset.sum_congr rfl (g := fun j => ω ^ (j * m)) ?_]
    · exact hpsum
    · intro j _
      rw [hζdef, ← pow_mul, mul_comm j m]
  have key : ∀ t : ℕ, ∑ j ∈ Finset.range (2 * t), ζ ^ j = (t : R) * (1 + ζ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : 2 * (t + 1) = 2 * t + 2 := by ring
      have h1 : ζ ^ (2 * t) = 1 := by rw [pow_mul, hζ2, one_pow]
      have h2 : ζ ^ (2 * t + 1) = ζ := by rw [pow_add, h1, pow_one, one_mul]
      rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
      push_cast
      ring
  have hm0 : (m : R) * (1 + ζ) = 0 := by
    have h := key m
    rw [← hmn] at h
    rw [hsumζ0] at h
    exact h.symm
  have hn_eq : (n : R) = (2 : R) * (m : R) := by rw [hmn]; push_cast; ring
  have hmul0 : (n : R) * (1 + ζ) = 0 := by
    rw [hn_eq]
    have e : (2 : R) * (m : R) * (1 + ζ) = 2 * ((m : R) * (1 + ζ)) := by ring
    rw [e, hm0, mul_zero]
  have h1ζ : (1 : R) + ζ = 0 := by
    have e : (1 : R) + ζ = Ring.inverse (n : R) * ((n : R) * (1 + ζ)) := by
      rw [← mul_assoc, Ring.inverse_mul_cancel (n : R) hn, one_mul]
    rw [e, hmul0, mul_zero]
  have hζ : ζ = -1 := by
    have := eq_neg_of_add_eq_zero_left (a := ζ) (b := (1 : R)) (by rw [add_comm]; exact h1ζ)
    simpa using this
  calc ψ ^ n = (ψ ^ 2) ^ m := by rw [hmn, pow_mul]
    _ = ω ^ m := by rw [hψ]
    _ = -1 := hζ

theorem entry_eq_of {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (t : ℕ) (ht : t < n)
    (v : Fin n) (hv : (v : ℕ) = t) : entry a (t : ℤ) = a v := by
  rw [entry_natCast a t ht]
  congr 1
  exact Fin.ext hv.symm

/-- Entrywise identification for the twisted sums (part 2). -/
theorem twist_entry {R : Type*} [CommRing R] {n : ℕ} {ψ : R} (hψn : ψ ^ n = -1)
    (a b : Fin n → R) (j k i : Fin n)
    (hmod : ((j : ℕ) + (k : ℕ)) % n = (i : ℕ)) (hj : (j : ℕ) ≤ (i : ℕ)) :
    (ψ ^ (j : ℕ) * a j) * (ψ ^ (k : ℕ) * b k) =
      ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ)) := by
  have hk : (j : ℕ) + (k : ℕ) = (i : ℕ) := by
    have hjk : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
    have hi : (i : ℕ) < n := i.isLt
    have hnm : (0 : ℕ) < n := by omega
    have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
    have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
    rw [hmod] at hdm
    interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
    · simp at hdm; omega
    · simp at hdm
      have : (j : ℕ) ≥ n := by omega
      have := j.isLt
      omega
  have hentry : entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ) = a j * b k := by
    rw [entry_eq_of a (j : ℕ) j.isLt j rfl]
    have e : ((i : ℕ) : ℤ) - (j : ℤ) = ((k : ℕ) : ℤ) := by
      have e1 : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by exact_mod_cast hk
      omega
    rw [show ((i : ℕ) - (j : ℤ) : ℤ) = ((k : ℕ) : ℤ) from e]
    rw [entry_eq_of b (k : ℕ) k.isLt k rfl]
  rw [hentry]
  have hpow : ψ ^ (j : ℕ) * ψ ^ (k : ℕ) = ψ ^ (i : ℕ) := by
    rw [← pow_add, hk]
  calc (ψ ^ (j : ℕ) * a j) * (ψ ^ (k : ℕ) * b k)
      = (ψ ^ (j : ℕ) * ψ ^ (k : ℕ)) * (a j * b k) := by ring
    _ = ψ ^ (i : ℕ) * (a j * b k) := by rw [hpow]

/-- Entrywise identification for the twisted sums, wrap case (part 2). -/
theorem twist_entry_neg {R : Type*} [CommRing R] {n : ℕ} {ψ : R} (hψn : ψ ^ n = -1)
    (a b : Fin n → R) (j k i : Fin n)
    (hmod : ((j : ℕ) + (k : ℕ)) % n = (i : ℕ)) (hj : (i : ℕ) < (j : ℕ)) :
    (ψ ^ (j : ℕ) * a j) * (ψ ^ (k : ℕ) * b k) =
      ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)))) := by
  have hsum : (j : ℕ) + (k : ℕ) = (i : ℕ) + n := by
    have hjk : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
    have hi : (i : ℕ) < n := i.isLt
    have hnm : (0 : ℕ) < n := by omega
    have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
    have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
    rw [hmod] at hdm
    interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
    · simp at hdm; omega
    · simp at hdm; omega
  have hentry : entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)) = a j * b k := by
    rw [entry_eq_of a (j : ℕ) j.isLt j rfl]
    have e : ((n : ℤ) + ((i : ℕ) : ℤ) - (j : ℤ)) = ((k : ℕ) : ℤ) := by
      have e1 : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) = ((i : ℕ) : ℤ) + (n : ℤ) := by exact_mod_cast hsum
      omega
    rw [show ((n : ℤ) + (i : ℕ) - (j : ℤ)) = ((k : ℕ) : ℤ) from e]
    rw [entry_eq_of b (k : ℕ) k.isLt k rfl]
  rw [hentry]
  have hpow : ψ ^ (j : ℕ) * ψ ^ (k : ℕ) = ψ ^ (i : ℕ) * (-1) := by
    rw [← pow_add, hsum, pow_add, hψn]

  calc (ψ ^ (j : ℕ) * a j) * (ψ ^ (k : ℕ) * b k)
      = (ψ ^ (j : ℕ) * ψ ^ (k : ℕ)) * (a j * b k) := by ring
    _ = ψ ^ (i : ℕ) * (-1) * (a j * b k) := by rw [hpow]
    _ = ψ ^ (i : ℕ) * (-(a j * b k)) := by ring

theorem pos_eq {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) (i j k : Fin n)
    (hmod : ((j : ℕ) + (k : ℕ)) % n = (i : ℕ)) :
    a j * b k = entry a (j : ℤ) * entry b (if (j : ℕ) ≤ (i : ℕ) then ((i : ℕ) - (j : ℤ) : ℤ) else ((n : ℤ) + (i : ℕ) - (j : ℤ))) := by
  rw [entry_eq_of a (j : ℕ) j.isLt j rfl]
  by_cases hj : (j : ℕ) ≤ (i : ℕ)
  · rw [if_pos hj]
    have hk : (j : ℕ) + (k : ℕ) = (i : ℕ) := by
      have hjk : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
      have hi : (i : ℕ) < n := i.isLt
      have hnm : (0 : ℕ) < n := by omega
      have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
      have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
      rw [hmod] at hdm
      interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
      · simp at hdm; omega
      · simp at hdm
        have : (j : ℕ) ≥ n := by omega
        have := j.isLt
        omega
    have e : ((i : ℕ) : ℤ) - (j : ℤ) = ((k : ℕ) : ℤ) := by
      have e1 : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by exact_mod_cast hk
      omega
    rw [show ((i : ℕ) - (j : ℤ) : ℤ) = ((k : ℕ) : ℤ) from e]
    rw [entry_eq_of b (k : ℕ) k.isLt k rfl]
  · rw [if_neg hj]
    have hsum : (j : ℕ) + (k : ℕ) = (i : ℕ) + n := by
      have hjk : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
      have hi : (i : ℕ) < n := i.isLt
      have hnm : (0 : ℕ) < n := by omega
      have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
      have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
      rw [hmod] at hdm
      interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
      · simp at hdm; omega
      · simp at hdm; omega
    have e : ((n : ℤ) + ((i : ℕ) : ℤ) - (j : ℤ)) = ((k : ℕ) : ℤ) := by
      have e1 : ((j : ℕ) : ℤ) + ((k : ℕ) : ℤ) = ((i : ℕ) : ℤ) + (n : ℤ) := by exact_mod_cast hsum
      omega
    rw [show ((n : ℤ) + (i : ℕ) - (j : ℤ)) = ((k : ℕ) : ℤ) from e]
    rw [entry_eq_of b (k : ℕ) k.isLt k rfl]

theorem theorem_7_2_aux {R : Type*} [CommRing R] (n : ℕ) (ω ψ : R) (hω : IsPrincipalRoot ω n)
    (hψ : ψ ^ 2 = ω) (hn : IsUnit (n : R)) (a b : Fin n → R) :
    posWrappedConv a b = idft ω (dft ω a * dft ω b) ∧
      (Even n ∨ ψ ^ n = -1 →
        (fun i : Fin n => ψ ^ (i : ℕ) * negWrappedConv a b i) =
          idft ω (dft ω (fun i : Fin n => ψ ^ (i : ℕ) * a i) *
            dft ω (fun i : Fin n => ψ ^ (i : ℕ) * b i))) := by
  obtain ⟨hωne, hωn, hsum⟩ := hω
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero] at hn
      obtain ⟨u, hu⟩ := hn
      have h01 : (0 : R) = 1 := by
        have hinv := u.inv_mul
        rw [hu, mul_zero] at hinv
        exact hinv
      have hω1 : ω = 1 := by
        calc ω = 1 * ω := (one_mul ω).symm
          _ = 0 * ω := by rw [← h01]
          _ = 0 := zero_mul ω
          _ = 1 := h01
      exact absurd hω1 hωne
    · exact h
  have e1 : ω * ω ^ (n - 1) = 1 := by
    have h := hωn
    rw [← Nat.sub_add_cancel hn1] at h
    rwa [pow_succ'] at h
  have hωu : IsUnit ω := IsUnit.of_mul_eq_one _ e1
  have hηω : Ring.inverse ω * ω = 1 := Ring.inverse_mul_cancel ω hωu
  have hηeq : Ring.inverse ω = ω ^ (n - 1) := by
    calc Ring.inverse ω = Ring.inverse ω * (ω * ω ^ (n - 1)) := by rw [e1, mul_one]
      _ = (Ring.inverse ω * ω) * ω ^ (n - 1) := by ring
      _ = ω ^ (n - 1) := by rw [hηω, one_mul]
  have hηpow : ∀ m : ℕ, (Ring.inverse ω) ^ m = ω ^ ((n - 1) * m) := by
    intro m
    rw [hηeq, ← pow_mul]
  constructor
  · funext i
    have hcol := collapse hωn hsum hn1 hn hηpow (fun _ => 1) (fun _ => 1) a b i
    simp only [one_mul, mul_one] at hcol
    rw [hcol]
    have hposi : posWrappedConv a b i
        = ∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then a j * entry b ((i : ℕ) - (j : ℤ) : ℤ)
            else a j * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)) := by
      have hRHS : (∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then a j * entry b ((i : ℕ) - (j : ℤ) : ℤ)
            else a j * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)))
          = ∑ j ∈ Finset.range n, (if j ≤ (i : ℕ) then entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ)
            else entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))) := by
        have hfin := Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ (i : ℕ) then entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ) else entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))) n
        rw [← hfin]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hjle : (j : ℕ) ≤ (i : ℕ)
        · rw [if_pos hjle, if_pos hjle, entry_eq_of a (j : ℕ) j.isLt j rfl]
        · rw [if_neg hjle, if_neg hjle, entry_eq_of a (j : ℕ) j.isLt j rfl]
      rw [hRHS]
      unfold posWrappedConv
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : (i : ℕ) + 1 ≤ n)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [if_pos (by omega : j ≤ (i : ℕ))]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [if_neg (by omega : ¬ j ≤ (i : ℕ))]
    rw [hposi]
    -- unique k via mod: collapse sum = ∑ j ∑ k, a j * b k * ite
    have hcollapse : ∀ j : Fin n, ∑ k : Fin n, a j * b k * (if ((j : ℕ) + (k : ℕ)) % n = (i : ℕ) then (1 : R) else 0)
        = if (j : ℕ) ≤ (i : ℕ) then a j * entry b ((i : ℕ) - (j : ℤ) : ℤ) else a j * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)) := by
      intro j
      by_cases hj : (j : ℕ) ≤ (i : ℕ)
      · rw [if_pos hj]
        set k0 : Fin n := ⟨(i : ℕ) - (j : ℕ), by have := i.isLt; omega⟩ with hk0
        have hjk : (j : ℕ) + (k0 : ℕ) = (i : ℕ) := by simp [hk0]; omega
        have hmod0 : ((j : ℕ) + (k0 : ℕ)) % n = (i : ℕ) := by
          rw [hjk]; exact Nat.mod_eq_of_lt i.isLt
        have huniq : ∀ k : Fin n, k ≠ k0 → ((j : ℕ) + (k : ℕ)) % n ≠ (i : ℕ) := by
          intro k hk_ne hmod
          apply hk_ne
          have hk_eq : (j : ℕ) + (k : ℕ) = (i : ℕ) := by
            have hjk2 : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
            have hi : (i : ℕ) < n := i.isLt
            have hnm : (0 : ℕ) < n := by omega
            have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
            have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
            rw [hmod] at hdm
            interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
            · simp at hdm; omega
            · simp at hdm
              have : (j : ℕ) ≥ n := by omega
              have := j.isLt
              omega
          apply Fin.ext
          simp [hk0]
          omega
        rw [Finset.sum_eq_single k0]
        · rw [if_pos hmod0]
          have e : ((i : ℕ) : ℤ) - (j : ℤ) = ((k0 : ℕ) : ℤ) := by
            have e1 : ((j : ℕ) : ℤ) + ((k0 : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by exact_mod_cast hjk
            omega
          rw [show ((i : ℕ) - (j : ℤ) : ℤ) = ((k0 : ℕ) : ℤ) from e, entry_eq_of b (k0 : ℕ) k0.isLt k0 rfl]
          ring
        · intro k _ hk_ne
          rw [if_neg (huniq k hk_ne), mul_zero]
        · simp
      · rw [if_neg hj]
        set k0 : Fin n := ⟨n + (i : ℕ) - (j : ℕ), by have := j.isLt; omega⟩ with hk0
        have hjk : (j : ℕ) + (k0 : ℕ) = (i : ℕ) + n := by simp [hk0]; omega
        have hmod0 : ((j : ℕ) + (k0 : ℕ)) % n = (i : ℕ) := by
          rw [hjk, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt i.isLt
        have huniq : ∀ k : Fin n, k ≠ k0 → ((j : ℕ) + (k : ℕ)) % n ≠ (i : ℕ) := by
          intro k hk_ne hmod
          apply hk_ne
          have hk_eq : (j : ℕ) + (k : ℕ) = (i : ℕ) + n := by
            have hjk2 : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
            have hi : (i : ℕ) < n := i.isLt
            have hnm : (0 : ℕ) < n := by omega
            have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
            have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
            rw [hmod] at hdm
            interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
            · simp at hdm; omega
            · simp at hdm; omega
          apply Fin.ext
          simp [hk0]
          omega
        rw [Finset.sum_eq_single k0]
        · rw [if_pos hmod0]
          have e : ((n : ℤ) + ((i : ℕ) : ℤ) - (j : ℤ)) = ((k0 : ℕ) : ℤ) := by
            have e1 : ((j : ℕ) : ℤ) + ((k0 : ℕ) : ℤ) = ((i : ℕ) : ℤ) + (n : ℤ) := by exact_mod_cast hjk
            omega
          rw [show ((n : ℤ) + (i : ℕ) - (j : ℤ)) = ((k0 : ℕ) : ℤ) from e, entry_eq_of b (k0 : ℕ) k0.isLt k0 rfl]
          ring
        · intro k _ hk_ne
          rw [if_neg (huniq k hk_ne), mul_zero]
        · simp
    apply Finset.sum_congr rfl
    intro j _
    exact (hcollapse j).symm
  · intro hEvOr
    have hψn : ψ ^ n = -1 := by
      rcases hEvOr with hEv | h
      · exact psi_pow_eq_neg_one hωn hsum hn1 hn hψ hEv
      · exact h
    funext i
    rw [collapse hωn hsum hn1 hn hηpow (fun j => ψ ^ j) (fun j => ψ ^ j) a b i]
    have hnegi : ψ ^ (i : ℕ) * negWrappedConv a b i
        = ∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ))
            else ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)))) := by
      have hRHS : (∑ j : Fin n, if (j : ℕ) ≤ (i : ℕ) then ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ))
            else ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)))))
          = ∑ j ∈ Finset.range n, (if j ≤ (i : ℕ) then ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ))
            else ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))))) := by
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ => if j ≤ (i : ℕ) then ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ)) else ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))))) n
      rw [hRHS]
      unfold negWrappedConv
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : (i : ℕ) + 1 ≤ n)]
      have hsplit1 : ∀ j ∈ Finset.range ((i : ℕ) + 1), (if j ≤ (i : ℕ) then ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ)) else ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))))) = ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ)) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [if_pos (by omega : j ≤ (i : ℕ))]
      rw [Finset.sum_congr rfl hsplit1]
      have hsplit2 : ∀ j ∈ Finset.Ico ((i : ℕ) + 1) n, (if j ≤ (i : ℕ) then ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ)) else ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))))) = ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ)))) := by
        intro j hj
        simp only [Finset.mem_Ico] at hj
        rw [if_neg (by omega : ¬ j ≤ (i : ℕ))]
      rw [Finset.sum_congr rfl hsplit2]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hnegi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (j : ℕ) ≤ (i : ℕ)
    · rw [if_pos hj]
      set k0 : Fin n := ⟨(i : ℕ) - (j : ℕ), by have := i.isLt; omega⟩ with hk0
      have hjk : (j : ℕ) + (k0 : ℕ) = (i : ℕ) := by simp [hk0]; omega
      have hmod0 : ((j : ℕ) + (k0 : ℕ)) % n = (i : ℕ) := by rw [hjk]; exact Nat.mod_eq_of_lt i.isLt
      have huniq : ∀ k : Fin n, k ≠ k0 → ((j : ℕ) + (k : ℕ)) % n ≠ (i : ℕ) := by
        intro k hk_ne hmod
        apply hk_ne
        have hk_eq : (j : ℕ) + (k : ℕ) = (i : ℕ) := by
          have hjk2 : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
          have hi : (i : ℕ) < n := i.isLt
          have hnm : (0 : ℕ) < n := by omega
          have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
          have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
          rw [hmod] at hdm
          interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
          · simp at hdm; omega
          · simp at hdm
            have : (j : ℕ) ≥ n := by omega
            have := j.isLt
            omega
        apply Fin.ext
        simp [hk0]
        omega
      rw [Finset.sum_eq_single k0]
      · rw [if_pos hmod0]
        have h := twist_entry hψn a b j k0 i hmod0 hj
        calc ψ ^ (i : ℕ) * (entry a (j : ℤ) * entry b ((i : ℕ) - (j : ℤ) : ℤ))
            = (ψ ^ (j : ℕ) * a j) * (ψ ^ (k0 : ℕ) * b k0) := h.symm
          _ = (ψ ^ (j : ℕ) * a j) * (ψ ^ (k0 : ℕ) * b k0) * 1 := by rw [mul_one]
      · intro k _ hk_ne
        rw [if_neg (huniq k hk_ne), mul_zero]
      · simp
    · rw [if_neg hj]
      have hj' : (i : ℕ) < (j : ℕ) := by omega
      set k0 : Fin n := ⟨n + (i : ℕ) - (j : ℕ), by have := j.isLt; omega⟩ with hk0
      have hjk : (j : ℕ) + (k0 : ℕ) = (i : ℕ) + n := by simp [hk0]; omega
      have hmod0 : ((j : ℕ) + (k0 : ℕ)) % n = (i : ℕ) := by rw [hjk, Nat.add_mod_right]; exact Nat.mod_eq_of_lt i.isLt
      have huniq : ∀ k : Fin n, k ≠ k0 → ((j : ℕ) + (k : ℕ)) % n ≠ (i : ℕ) := by
        intro k hk_ne hmod
        apply hk_ne
        have hk_eq : (j : ℕ) + (k : ℕ) = (i : ℕ) + n := by
          have hjk2 : (j : ℕ) + (k : ℕ) < 2 * n := by have h1 := j.isLt; have h2 := k.isLt; omega
          have hi : (i : ℕ) < n := i.isLt
          have hnm : (0 : ℕ) < n := by omega
          have hdm := Nat.div_add_mod ((j : ℕ) + (k : ℕ)) n
          have hq : ((j : ℕ) + (k : ℕ)) / n < 2 := Nat.div_lt_of_lt_mul (by omega : (j : ℕ) + (k : ℕ) < n * 2)
          rw [hmod] at hdm
          interval_cases hq' : ((j : ℕ) + (k : ℕ)) / n
          · simp at hdm; omega
          · simp at hdm; omega
        apply Fin.ext
        simp [hk0]
        omega
      rw [Finset.sum_eq_single k0]
      · rw [if_pos hmod0]
        have h := twist_entry_neg hψn a b j k0 i hmod0 hj'
        calc ψ ^ (i : ℕ) * (-(entry a (j : ℤ) * entry b ((n : ℤ) + (i : ℕ) - (j : ℤ))))
            = (ψ ^ (j : ℕ) * a j) * (ψ ^ (k0 : ℕ) * b k0) := h.symm
          _ = (ψ ^ (j : ℕ) * a j) * (ψ ^ (k0 : ℕ) * b k0) * 1 := by rw [mul_one]
      · intro k _ hk_ne
        rw [if_neg (huniq k hk_ne), mul_zero]
      · simp

end AHU.FFT

theorem solution {R : Type*} [CommRing R] (n : ℕ) (ω ψ : R) (hω : AHU.FFT.IsPrincipalRoot ω n)
    (hψ : ψ ^ 2 = ω) (hn : IsUnit (n : R)) (a b : Fin n → R) :
    AHU.FFT.posWrappedConv a b = AHU.FFT.idft ω (AHU.FFT.dft ω a * AHU.FFT.dft ω b) ∧
      (Even n ∨ ψ ^ n = -1 →
        (fun i : Fin n => ψ ^ (i : ℕ) * AHU.FFT.negWrappedConv a b i) =
          AHU.FFT.idft ω (AHU.FFT.dft ω (fun i : Fin n => ψ ^ (i : ℕ) * a i) *
            AHU.FFT.dft ω (fun i : Fin n => ψ ^ (i : ℕ) * b i))) :=
  AHU.FFT.theorem_7_2_aux n ω ψ hω hψ hn a b

