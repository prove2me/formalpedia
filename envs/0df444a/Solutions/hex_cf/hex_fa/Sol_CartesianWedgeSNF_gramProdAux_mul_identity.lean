-- Prove2me | solution 1 for CartesianWedgeSNF.gramProdAux_mul_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:22:27.850349+00:00
-- url     : https://prove2.me/submissions/6e215f2b-5bb0-43d6-ba56-2bf5b75dda9a

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem solution (N : Nat) :
    ∀ ns : List Nat,
      (∀ x ∈ ns, x ≥ 1 ∧ x ∣ N) ->
      selfPowProd ns * gramProdAux N ns = listProd ns * N ^ (sumMinusOne ns) := by
  intro ns
  induction ns with
  | nil =>
    intro _
    simp [selfPowProd, gramProdAux, listProd, sumMinusOne]
  | cons x xs ih =>
    intro hmem
    have hx := hmem x (by simp)
    have hxs : ∀ y ∈ xs, y ≥ 1 ∧ y ∣ N := fun y hy => hmem y (by simp [hy])
    have ih_eq := ih hxs
    simp only [selfPowProd, gramProdAux, listProd, sumMinusOne]
    have hx_pos : x ≥ 1 := hx.1
    have hx_dvd : x ∣ N := hx.2
    have hmul_div : x * (N / x) = N := Nat.mul_div_cancel' hx_dvd
    have hpow_split : x ^ x = x * x ^ (x - 1) := by
      have hsucc : x = (x - 1) + 1 := by omega
      calc x ^ x = x ^ ((x - 1) + 1) := congrArg (x ^ ·) hsucc
        _ = x * x ^ (x - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomb : x ^ x * (N / x) ^ (x - 1) = x * N ^ (x - 1) := by
      rw [hpow_split, Nat.mul_assoc, ← Nat.mul_pow, hmul_div]
    calc
      (x ^ x * selfPowProd xs) * ((N / x) ^ (x - 1) * gramProdAux N xs)
          = (x ^ x * (N / x) ^ (x - 1)) * (selfPowProd xs * gramProdAux N xs) := by
            rw [Nat.mul_assoc (x ^ x), ← Nat.mul_assoc (selfPowProd xs),
                Nat.mul_comm (selfPowProd xs) ((N / x) ^ (x - 1)),
                Nat.mul_assoc ((N / x) ^ (x - 1)), ← Nat.mul_assoc (x ^ x)]
      _ = (x * N ^ (x - 1)) * (listProd xs * N ^ sumMinusOne xs) := by
            rw [hcomb, ih_eq]
      _ = (x * listProd xs) * (N ^ (x - 1) * N ^ sumMinusOne xs) := by
            rw [Nat.mul_assoc x, ← Nat.mul_assoc (N ^ (x - 1)),
                Nat.mul_comm (N ^ (x - 1)) (listProd xs),
                Nat.mul_assoc (listProd xs), ← Nat.mul_assoc x]
      _ = (x * listProd xs) * N ^ ((x - 1) + sumMinusOne xs) := by
            rw [← Nat.pow_add]
