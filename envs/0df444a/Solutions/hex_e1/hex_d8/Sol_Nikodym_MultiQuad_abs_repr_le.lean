-- Prove2me | solution 1 for Nikodym.MultiQuad.abs_repr_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:22:18.661959+00:00
-- url     : https://prove2.me/submissions/44b9879a-3d49-42c0-a53d-a780293a3f81

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_f7.hex_12.Thm_Nikodym_MultiQuad_sum_sgn_mul_emb
import Theorems.hex_f1.hex_6e.Thm_Nikodym_MultiQuad_one_le_sqrt_prod
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {x : Order r} {T : ℝ}
    (hx : ∀ ε, |emb r ε x| ≤ T) (S : Finset (Fin m)) :
    |((monoBasis hr1 hsq hcop).repr x S : ℝ)| ≤ T := by
  set c : ℝ := ((monoBasis hr1 hsq hcop).repr x S : ℝ) with hc
  have hsqrt := one_le_sqrt_prod hr1 S
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hbound : |∑ ε : Fin m → ℤˣ, (sgn ε S : ℝ) * emb r ε x| ≤ 2 ^ m * T := by
    calc |∑ ε : Fin m → ℤˣ, (sgn ε S : ℝ) * emb r ε x|
        ≤ ∑ ε : Fin m → ℤˣ, |(sgn ε S : ℝ) * emb r ε x| := abs_sum_le_sum_abs _ _
      _ = ∑ ε : Fin m → ℤˣ, |emb r ε x| := by
          refine sum_congr rfl fun ε _ ↦ ?_
          rw [abs_mul, ← Int.cast_abs, abs_sgn, Int.cast_one, one_mul]
      _ ≤ ∑ _ε : Fin m → ℤˣ, T := sum_le_sum fun ε _ ↦ hx ε
      _ = 2 ^ m * T := by
          simp [sum_const, card_univ, Fintype.card_units_int]
  rw [sum_sgn_mul_emb hr1 hsq hcop x S, ← hc, abs_mul, abs_mul, abs_of_pos h2,
    abs_of_pos (by linarith : 0 < Real.sqrt (∏ j ∈ S, (r j : ℝ)))] at hbound
  have h3 : 2 ^ m * |c| ≤ 2 ^ m * T := by
    calc 2 ^ m * |c| = 2 ^ m * |c| * 1 := by ring
      _ ≤ 2 ^ m * |c| * Real.sqrt (∏ j ∈ S, (r j : ℝ)) := by gcongr
      _ ≤ 2 ^ m * T := hbound
  exact le_of_mul_le_mul_left h3 h2
end Nikodym.MultiQuad
