-- Prove2me | solution 1 for BN.CP.Pair.rankOne_pair_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:59:40.757051+00:00
-- url     : https://prove2.me/submissions/7f7b4d4d-32ae-4387-a6ca-2b83bfebdbcb

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_11.hex_90.Thm_BN_CP_Pair_pairLeft_eq
import Theorems.hex_a1.hex_b2.Thm_BN_CP_Pair_pairRight_eq
import Theorems.hex_a8.hex_57.Thm_BN_CP_Pair_vecMulVec_add_self
import Theorems.hex_bf.hex_a3.Thm_BN_CP_Pair_vecMulVec_sub_self
import Theorems.hex_05.hex_57.Thm_BN_CP_Pair_vecMulVec_smul_self
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {p : n → ℝ} {i j : n} (hij : i ≠ j)
    (hab : 0 < p i + p j) :
    vecMulVec p p + (p i * p j) • vecMulVec (e i - e j) (e i - e j) =
      (p i / (p i + p j)) • vecMulVec (pairLeft p i j) (pairLeft p i j) +
        (p j / (p i + p j)) • vecMulVec (pairRight p i j) (pairRight p i j) := by
  set a := p i
  set b := p j
  set s := a + b
  set d := e i - e j
  have hs : s ≠ 0 := hab.ne'
  have hU : pairLeft p i j = p + b • d := pairLeft_eq p hij
  have hV : pairRight p i j = p - a • d := pairRight_eq p hij
  have hUU :
      vecMulVec (pairLeft p i j) (pairLeft p i j) =
        vecMulVec p p + b • (vecMulVec p d + vecMulVec d p) + (b * b) • vecMulVec d d := by
    rw [hU, vecMulVec_add_self, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul_self]
    rw [smul_add]
    abel
  have hVV :
      vecMulVec (pairRight p i j) (pairRight p i j) =
        vecMulVec p p - a • (vecMulVec p d + vecMulVec d p) + (a * a) • vecMulVec d d := by
    rw [hV, vecMulVec_sub_self, vecMulVec_smul, smul_vecMulVec, vecMulVec_smul_self]
    rw [smul_add]
    abel
  ext x y
  have h1 := congr_fun (congr_fun hUU x) y
  have h2 := congr_fun (congr_fun hVV x) y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2]
  field_simp [hs]
  ring
end BN
