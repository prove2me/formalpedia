-- Prove2me | solution 1 for Nikodym.MultiQuad.repr_eq_zero_of_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:46:30.317711+00:00
-- url     : https://prove2.me/submissions/c16fe8b7-bdff-4d0a-b32e-99e0863e7b93

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_23.hex_0e.Thm_Nikodym_MultiQuad_conj_mono
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
import Theorems.hex_34.hex_9e.Thm_Nikodym_MultiQuad_exists_repr
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_21.hex_cd.Thm_Nikodym_MultiQuad_reduce_gen
import Theorems.hex_7e.hex_9f.Thm_Nikodym_MultiQuad_reduce_intCast
import Theorems.hex_6d.hex_8c.Thm_Nikodym_MultiQuad_repr_eq_of_sum_eq
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one
attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.reduce_gen
attribute [local simp] Nikodym.MultiQuad.reduce_intCast
attribute [local simp] Nikodym.MultiQuad.sgn_empty



set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {y : Order r}
    (hy : ∀ δ, conj r δ y = y) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    (monoBasis hr1 hsq hcop).repr y S = 0 := by
  obtain ⟨c, hc⟩ := exists_repr r y
  subst hc
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hS
  set δ : Fin m → ℤˣ := Pi.mulSingle j (-1) with hδdef
  have hδ : sgn δ S = -1 := by
    rw [sgn, ← mul_prod_erase S _ hj, prod_eq_one fun x hx ↦ ?_]
    · simp [δ]
    · simp [δ, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hx)]
  have h1 : (monoBasis hr1 hsq hcop).repr (∑ T, (c T : Order r) * mono r T) S = c S :=
    repr_eq_of_sum_eq hr1 hsq hcop rfl S
  have h2 : (monoBasis hr1 hsq hcop).repr (∑ T, (c T : Order r) * mono r T) S =
      sgn δ S * c S := by
    have h := hy δ
    simp only [map_sum, map_mul, conj_intCast, conj_mono] at h
    refine repr_eq_of_sum_eq hr1 hsq hcop (c := fun T ↦ sgn δ T * c T)
      (h.symm.trans (sum_congr rfl fun T _ ↦ ?_)) S
    push_cast
    ring
  rw [h1] at h2 ⊢
  rw [hδ] at h2
  linarith
end Nikodym.MultiQuad
