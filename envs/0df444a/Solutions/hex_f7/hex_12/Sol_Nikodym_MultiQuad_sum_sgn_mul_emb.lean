-- Prove2me | solution 1 for Nikodym.MultiQuad.sum_sgn_mul_emb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:12:15.974821+00:00
-- url     : https://prove2.me/submissions/9b70d075-1010-4f8c-826b-b307c8c20b46

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_6d.hex_8c.Thm_Nikodym_MultiQuad_repr_eq_of_sum_eq
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_63.hex_01.Thm_Nikodym_MultiQuad_sum_sgn_mul_sgn
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_a4.hex_ad.Thm_Nikodym_MultiQuad_emb_mono
import Theorems.hex_34.hex_9e.Thm_Nikodym_MultiQuad_exists_repr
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
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) (T : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * emb r ε x =
      2 ^ m * ((monoBasis hr1 hsq hcop).repr x T : ℝ) * Real.sqrt (∏ j ∈ T, (r j : ℝ)) := by
  obtain ⟨c, hc⟩ := exists_repr r x
  rw [repr_eq_of_sum_eq hr1 hsq hcop hc T, hc]
  simp only [map_sum, map_mul, emb_intCast, emb_mono, mul_sum]
  rw [sum_comm]
  have key : ∀ S : Finset (Fin m),
      ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * ((c S : ℝ) * ((sgn ε S : ℝ) *
        Real.sqrt (∏ j ∈ S, (r j : ℝ)))) =
      if S = T then 2 ^ m * (c T : ℝ) * Real.sqrt (∏ j ∈ T, (r j : ℝ)) else 0 := by
    intro S
    have h : ∑ ε : Fin m → ℤˣ, ((sgn ε S * sgn ε T : ℤ) : ℝ) =
        if S = T then (2 : ℝ) ^ m else 0 := by
      rw [← Int.cast_sum, sum_sgn_mul_sgn]
      split_ifs <;> simp
    calc ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * ((c S : ℝ) * ((sgn ε S : ℝ) *
          Real.sqrt (∏ j ∈ S, (r j : ℝ))))
        = (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) *
            ∑ ε : Fin m → ℤˣ, ((sgn ε S * sgn ε T : ℤ) : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun ε _ ↦ ?_
          push_cast
          ring
      _ = _ := by
          rw [h]
          split_ifs with hST
          · subst hST
            ring
          · simp
  simp_rw [key]
  simp
end Nikodym.MultiQuad
