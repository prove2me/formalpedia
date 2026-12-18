-- Prove2me | solution 1 for MlDsaParams.sizes_table
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T00:32:00.309205+00:00
-- url     : https://prove2.me/submissions/15e622de-23f7-4c6a-bc28-b315952230aa

import Mathlib
import Definitions.hex_84.hex_d9.Def_MlDsaParams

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

theorem solution :
    (MlDsaParams.mlDsa44.pkBytes = 1312 ∧ MlDsaParams.mlDsa44.skBytes = 2560 ∧
      MlDsaParams.mlDsa44.sigBytes = 2420) ∧
    (MlDsaParams.mlDsa65.pkBytes = 1952 ∧ MlDsaParams.mlDsa65.skBytes = 4032 ∧
      MlDsaParams.mlDsa65.sigBytes = 3309) ∧
    (MlDsaParams.mlDsa87.pkBytes = 2592 ∧ MlDsaParams.mlDsa87.skBytes = 4896 ∧
      MlDsaParams.mlDsa87.sigBytes = 4627) := by
  simp only [MlDsaParams.ParamSet.pkBytes, MlDsaParams.ParamSet.skBytes,
    MlDsaParams.ParamSet.sigBytes, MlDsaParams.mlDsa44, MlDsaParams.mlDsa65,
    MlDsaParams.mlDsa87]
  rw [b23, b3, b4, b17, b19]
  norm_num
