-- Prove2me | solution 1 for MlDsaJose.jws_encoded_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:59:18.394485+00:00
-- url     : https://prove2.me/submissions/40b7e791-fa27-43dc-8a08-90731f2fbff2

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose
import Definitions.hex_84.hex_d9.Def_MlDsaParams

open MlDsaJose

private theorem b64_length_aux (l : List Byte) : (b64 l).length = (4 * l.length + 2) / 3 := by
  induction l using b64.induct with
  | case1 a b c rest ih => simp only [b64, List.length_cons, ih]; omega
  | case2 a b => simp [b64]
  | case3 a => simp [b64]
  | case4 => simp [b64]

private theorem bitlen_eq (a n : ℕ) (h1 : a < 2 ^ n) (h2 : 2 ^ (n - 1) ≤ a) (hn : 0 < n) :
    MlDsaParams.bitlen a = n := by
  unfold MlDsaParams.bitlen
  apply le_antisymm
  · exact Nat.size_le.2 h1
  · have : n - 1 < Nat.size a := Nat.lt_size.2 h2
    omega

private theorem b23 : MlDsaParams.bitlen (8380417 - 1) = 23 :=
  bitlen_eq _ _ (by norm_num) (by norm_num) (by norm_num)
private theorem b3 : MlDsaParams.bitlen (2 * 2) = 3 :=
  bitlen_eq _ _ (by norm_num) (by norm_num) (by norm_num)
private theorem b4 : MlDsaParams.bitlen (2 * 4) = 4 :=
  bitlen_eq _ _ (by norm_num) (by norm_num) (by norm_num)
private theorem b17 : MlDsaParams.bitlen (2 ^ 17 - 1) = 17 :=
  bitlen_eq _ _ (by norm_num) (by norm_num) (by norm_num)
private theorem b19 : MlDsaParams.bitlen (2 ^ 19 - 1) = 19 :=
  bitlen_eq _ _ (by norm_num) (by norm_num) (by norm_num)

private theorem sizes :
    (MlDsaParams.mlDsa44.pkBytes = 1312 ∧ MlDsaParams.mlDsa44.sigBytes = 2420) ∧
    (MlDsaParams.mlDsa65.pkBytes = 1952 ∧ MlDsaParams.mlDsa65.sigBytes = 3309) ∧
    (MlDsaParams.mlDsa87.pkBytes = 2592 ∧ MlDsaParams.mlDsa87.sigBytes = 4627) := by
  simp only [MlDsaParams.ParamSet.pkBytes, MlDsaParams.ParamSet.sigBytes, MlDsaParams.mlDsa44,
    MlDsaParams.mlDsa65, MlDsaParams.mlDsa87]
  rw [b23, b17, b19]
  norm_num

theorem solution :
    (∀ s : List Byte, s.length = MlDsaParams.mlDsa44.sigBytes → (b64 s).length = 3227) ∧
    (∀ s : List Byte, s.length = MlDsaParams.mlDsa65.sigBytes → (b64 s).length = 4412) ∧
    (∀ s : List Byte, s.length = MlDsaParams.mlDsa87.sigBytes → (b64 s).length = 6170) ∧
    (∀ p : List Byte, p.length = MlDsaParams.mlDsa44.pkBytes → (b64 p).length = 1750) ∧
    (∀ p : List Byte, p.length = MlDsaParams.mlDsa65.pkBytes → (b64 p).length = 2603) ∧
    (∀ p : List Byte, p.length = MlDsaParams.mlDsa87.pkBytes → (b64 p).length = 3456) ∧
    (∀ d : List Byte, d.length = 32 → (b64 d).length = 43) := by
  obtain ⟨⟨p44, s44⟩, ⟨p65, s65⟩, ⟨p87, s87⟩⟩ := sizes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s hs <;> rw [b64_length_aux, hs]
  · rw [s44]
  · rw [s65]
  · rw [s87]
  · rw [p44]
  · rw [p65]
  · rw [p87]
